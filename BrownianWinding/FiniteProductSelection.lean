import Mathlib.MeasureTheory.Constructions.Pi

namespace BrownianWinding

open MeasureTheory

/-- The projection to an enumerated subset of coordinates preserves the
corresponding finite product of probability measures. -/
theorem measurePreserving_select_product {ι κ Ω : Type*}
    [Fintype ι] [Fintype κ] [MeasurableSpace Ω]
    (θ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (θ i)] (s : Finset ι) (e : κ ≃ s) :
    MeasurePreserving (fun (w : ι → Ω) (i : κ) => w (e i))
      (Measure.pi θ) (Measure.pi fun i => θ (e i)) := by
  classical
  have hSub : MeasurePreserving (fun (w : ι → Ω) (i : s) => w i)
      (Measure.pi θ) (Measure.pi fun i : s => θ i) := by
    have hSplit := measurePreserving_piEquivPiSubtypeProd θ (fun i => i ∈ s)
    have hSubtype : (Subtype.fintype (fun i => i ∈ s) : Fintype {i // i ∈ s}) =
        Finset.Subtype.fintype s := Subsingleton.elim _ _
    rw [hSubtype] at hSplit
    exact (measurePreserving_fst (μ := Measure.pi fun i : s => θ i)
      (ν := Measure.pi fun i : {j // j ∉ s} => θ i)).comp
      hSplit
  let E := MeasurableEquiv.piCongrLeft (fun _ : s => Ω) e
  have hE : MeasurePreserving E (Measure.pi fun i => θ (e i)) (Measure.pi fun i : s => θ i) :=
    measurePreserving_piCongrLeft (α := fun _ : s => Ω) (fun i : s => θ i) e
  exact (MeasurePreserving.symm E hE).comp hSub

#print axioms measurePreserving_select_product

end BrownianWinding
