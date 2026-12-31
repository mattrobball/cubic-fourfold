module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Topology.KrullDimension.Local
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.OfDim
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
public import Mathlib.AlgebraicGeometry.OpenImmersion

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A scheme smooth over a field is smooth of one relative dimension near each point, and its
local dimension there is that relative dimension. -/
lemma smoothOfRelativeDimension_near {P : Scheme.{u}} {k : Type u} [Field k]
    (q : P ⟶ Spec (CommRingCat.of k)) [Smooth q] (x : P) :
    ∃ (P' : Scheme.{u}) (o : P' ⟶ P) (d : ℕ) (x' : P'),
      IsOpenImmersion o ∧ o x' = x ∧ SmoothOfRelativeDimension d (o ≫ q) ∧
        TauCeti.topologicalKrullDimAt P x = ((d : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨V, d, hx, hV⟩ := q.exists_smoothOfRelativeDimension_ι_comp_of_smooth x
  have hp : PureRelativeDimension d (V.ι ≫ q) :=
    ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension (V.ι ≫ q)).mp hV).2
  have h1 : TauCeti.IsPureDimensional d (V.toScheme : Type u) :=
    ((pureRelativeDimension_iff_of_field (V.ι ≫ q)).mp hp).2
  letI : (V.toScheme : Scheme).Over (Spec (.of k)) := OverClass.ofHom (V.ι ≫ q)
  have hV2 : (V.toScheme : Scheme) ↘ Spec (.of k) = V.ι ≫ q := rfl
  have hLFT : LocallyOfFiniteType (V.toScheme ↘ Spec (.of k)) := by
    rw [hV2]; infer_instance
  have hdimV : TauCeti.topologicalKrullDimAt (V.toScheme : Type u) ⟨x, hx⟩
      = ((d : ℕ∞) : WithBot ℕ∞) :=
    TauCeti.AlgebraicGeometry.topologicalKrullDimAt_eq_of_isPureDimensional k h1 ⟨x, hx⟩
  have hdimP : TauCeti.topologicalKrullDimAt (V.toScheme : Type u) (⟨x, hx⟩ : V.toScheme)
      = TauCeti.topologicalKrullDimAt P x :=
    Topology.IsOpenEmbedding.topologicalKrullDimAt_eq
      (Scheme.Hom.isOpenEmbedding (V.ι : V.toScheme ⟶ P)) ⟨x, hx⟩
  exact ⟨V.toScheme, V.ι, d, ⟨x, hx⟩, inferInstance, rfl, hV, hdimP.symm.trans hdimV⟩

/-- A smooth morphism of schemes that is smooth of relative dimension `d` on an open
neighbourhood of a point has the same relative dimension on some open neighbourhood of the
point. -/
lemma smoothOfRelativeDimension_of_comp_open {P T : Scheme.{u}} (f : P ⟶ T) [Smooth f]
    (U : P.Opens) (w : U) (d : ℕ) (hU : SmoothOfRelativeDimension d (U.ι ≫ f)) :
    ∃ (P' : Scheme.{u}) (o : P' ⟶ P) (w' : P'),
      IsOpenImmersion o ∧ o w' = (w : P) ∧ SmoothOfRelativeDimension d (o ≫ f) := by
  obtain ⟨V, k, hw, hV⟩ := f.exists_smoothOfRelativeDimension_ι_comp_of_smooth (w : P)
  let W : P.Opens := U ⊓ V
  have hwW : (w : P) ∈ W := ⟨w.2, hw⟩
  have hjU_ex : ∃ jU : W.toScheme ⟶ U.toScheme, IsOpenImmersion jU ∧ jU ≫ U.ι = W.ι := by
    have h : Set.range (W.ι : W.toScheme ⟶ P) ⊆
        Set.range (U.ι : U.toScheme ⟶ P) := by
      rintro _ ⟨y, rfl⟩
      refine ⟨⟨(W.ι y : P), y.2.1⟩, rfl⟩
    exact ⟨IsOpenImmersion.lift U.ι W.ι h, inferInstance, IsOpenImmersion.lift_fac U.ι W.ι h⟩
  have hjV_ex : ∃ jV : W.toScheme ⟶ V.toScheme, IsOpenImmersion jV ∧ jV ≫ V.ι = W.ι := by
    have h : Set.range (W.ι : W.toScheme ⟶ P) ⊆
        Set.range (V.ι : V.toScheme ⟶ P) := by
      rintro _ ⟨y, rfl⟩
      refine ⟨⟨(W.ι y : P), y.2.2⟩, rfl⟩
    exact ⟨IsOpenImmersion.lift V.ι W.ι h, inferInstance, IsOpenImmersion.lift_fac V.ι W.ι h⟩
  obtain ⟨jU, hjoU, hjU⟩ := hjU_ex
  obtain ⟨jV, hjoV, hjV⟩ := hjV_ex
  have hkW : SmoothOfRelativeDimension k (W.ι ≫ f) := by
    have h := IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension.{u} k) hV jV
    have h2 : jV ≫ (V.ι ≫ f) = W.ι ≫ f := by rw [← Category.assoc, hjV]
    rw [← h2]
    exact h
  have hdW : SmoothOfRelativeDimension d (W.ι ≫ f) := by
    have h := IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension.{u} d) hU jU
    have h2 : jU ≫ (U.ι ≫ f) = W.ι ≫ f := by rw [← Category.assoc, hjU]
    rw [← h2]
    exact h
  have hpurek : PureRelativeDimension k (W.ι ≫ f) :=
    ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hkW).2
  have hpured : PureRelativeDimension d (W.ι ≫ f) :=
    ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hdW).2
  haveI : Nonempty W.toScheme := ⟨⟨(w : P), hwW⟩⟩
  have hkd : k = d := PureRelativeDimension.unique (W.ι ≫ f)
  exact ⟨V.toScheme, V.ι, ⟨(w : P), hw⟩, inferInstance, rfl, hkd ▸ hV⟩

/-- A scheme smooth over a field `k`, with smooth structure map `q : P ⟶ Spec k` and a point
`w ∈ P` where `q` is smooth of relative dimension `d` on an open neighbourhood, has local
dimension `d` at `w`. -/
lemma dimAt_of_smoothOfRelativeDimension {P : Scheme.{u}} {k : Type u} [Field k]
    (q : P ⟶ Spec (CommRingCat.of k)) [Smooth q] (U : P.Opens) (w : U) (d : ℕ)
    (hU : SmoothOfRelativeDimension d (U.ι ≫ q)) :
    TauCeti.topologicalKrullDimAt P (w : P) = ((d : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨P', o, w', hoo, how, hsm⟩ := smoothOfRelativeDimension_of_comp_open q U w d hU
  -- `o ≫ q` is smooth of relative dimension `d`, hence `P'` is pure of dimension `d`
  have hp : PureRelativeDimension d (o ≫ q) :=
    ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hsm).2
  have h1 : TauCeti.IsPureDimensional d (P' : Type u) :=
    ((pureRelativeDimension_iff_of_field (o ≫ q)).mp hp).2
  classical
  letI : (P' : Scheme).Over (Spec (.of k)) := OverClass.ofHom (o ≫ q)
  have hq' : (P' : Scheme) ↘ Spec (.of k) = o ≫ q := rfl
  have hLFT : LocallyOfFiniteType (P' ↘ Spec (.of k)) := by
    rw [hq']; infer_instance
  have hdimP' : TauCeti.topologicalKrullDimAt (P' : Type u) w' = ((d : ℕ∞) : WithBot ℕ∞) :=
    TauCeti.AlgebraicGeometry.topologicalKrullDimAt_eq_of_isPureDimensional k h1 w'
  have hopen : TauCeti.topologicalKrullDimAt (P' : Type u) w' = TauCeti.topologicalKrullDimAt P (w : P) := by
    rw [← how]
    exact Topology.IsOpenEmbedding.topologicalKrullDimAt_eq (Scheme.Hom.isOpenEmbedding o) w'
  exact hopen.symm.trans hdimP'

end HodgeAtoms.Stack
