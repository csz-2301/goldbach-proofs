import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

open MeasureTheory

namespace MeasureTheory.Measure

theorem isProbabilityMeasure_map
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β}
    (_hf : AEMeasurable f μ) : IsProbabilityMeasure (μ.map f) :=
  inferInstance

end MeasureTheory.Measure

