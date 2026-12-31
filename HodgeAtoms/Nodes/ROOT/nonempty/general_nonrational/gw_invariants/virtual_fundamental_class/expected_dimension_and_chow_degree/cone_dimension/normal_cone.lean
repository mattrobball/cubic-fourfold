module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Topology.KrullDimension.Local
public import TauCeti.AlgebraicGeometry.NormalCone.Pullback
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.OfDim
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading.scheme_normal_cone_pure_dimension

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open TauCeti

namespace HodgeAtoms.Stack

/-- Every point `v` of the normal cone of a closed immersion `i : W ⟶ P`, with `P` smooth over a
field, has an open neighbourhood which is locally of finite type over the field and has the same
dimension `d` at `v` as `P` has at the point under `v`. -/
theorem exists_open_normalCone_chart {k : Type} [Field k] {W P : Scheme.{0}}
    [P.Over (Spec (CommRingCat.of k))]
    [Smooth (P ↘ Spec (CommRingCat.of k))]
    (i : W ⟶ P) [IsClosedImmersion i] (v : i.normalCone) :
    ∃ (d : ℕ) (C' : Scheme.{0}) (φ : C' ⟶ i.normalCone) (v' : C'),
      IsOpenImmersion φ ∧ φ v' = v ∧
      TauCeti.topologicalKrullDimAt C' v' = (d : WithBot ℕ∞) ∧
      TauCeti.topologicalKrullDimAt P (i (i.normalConeToBase v)) = (d : WithBot ℕ∞) ∧
      LocallyOfFiniteType (φ ≫ i.normalConeToBase ≫ i ≫ (P ↘ Spec (CommRingCat.of k))) := by
  have hlftP : LocallyOfFinitePresentation (P ↘ Spec (CommRingCat.of k)) := inferInstance
  set wW : W := i.normalConeToBase v
  set w : P := i wW
  set d : ℕ := (FiniteLocallyFreeSheaf.relativeDifferentials k P).rank w
  have hw' : w ∈ smoothLocusOfDim k P d := mem_smoothLocusOfDim_iff_of_smooth.mpr rfl
  let P' : Scheme := (smoothLocusOfDim k P d).toScheme
  let o : P' ⟶ P := (smoothLocusOfDim k P d).ι
  let w' : P' := ⟨w, hw'⟩
  have ho_w' : o w' = w := rfl
  -- `P'` is smooth of relative dimension `d` over `k`, hence pure of dimension `d`
  have hP'sod : SmoothOfRelativeDimension d (P' ↘ Spec (.of k)) :=
    smoothOfRelativeDimension_smoothLocusOfDim (R := k) (X := P) d
  have hP'pure : TauCeti.IsPureDimensional d P' :=
    ((pureRelativeDimension_iff_of_field (P' ↘ Spec (.of k))).mp
      ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hP'sod).2).2
  -- base change of `i` along the open immersion `o`
  let W' : Scheme := pullback o i
  let i' : W' ⟶ P' := pullback.fst o i
  let g : W' ⟶ W := pullback.snd o i
  haveI : IsClosedImmersion i' := inferInstance
  have hpb : IsPullback i' g o i := IsPullback.of_hasPullback o i
  have hsmP' : Smooth (P' ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth d _
  have hBoth : TauCeti.IsPureDimensional d i'.normalCone ∧
      LocallyOfFiniteType (i'.normalConeToBase ≫ i' ≫ (P' ↘ Spec (.of k))) :=
    HodgeAtoms.schemeNormalCone_pureDimension_aux (p := P' ↘ Spec (.of k)) i' d hP'pure
  have hConePure : TauCeti.IsPureDimensional d i'.normalCone := hBoth.1
  -- the open immersion from the pulled-back normal cone to the normal cone
  have hflat : Flat o := inferInstance
  have hiso : IsIso (AlgebraicGeometry.Scheme.Hom.normalConeToPullback hpb) := inferInstance
  have hopen : IsOpenImmersion (pullback.fst i.normalConeToBase g) := inferInstance
  have hφ : IsOpenImmersion
      (AlgebraicGeometry.Scheme.Hom.normalConeToPullback hpb ≫
        pullback.fst i.normalConeToBase g) :=
    IsOpenImmersion.comp _ _
  -- the point `w` lies in the open `P'`, so `wW` lies in the range of `g`
  have hrange : Set.range (g : W' → W) =
      (i : W → P) ⁻¹' (smoothLocusOfDim k P d : Set P) := by
    have h1 := IsOpenImmersion.range_pullbackSnd (f := o) (g := i)
    have h2 : o.opensRange = smoothLocusOfDim k P d := Scheme.Opens.opensRange_ι _
    simpa [g, h2] using h1
  have hwW_range : wW ∈ Set.range (g : W' → W) := by
    rw [hrange]
    exact hw'
  -- a point `v'` of the pulled-back normal cone mapping to `v`
  obtain ⟨z, hz⟩ := hwW_range
  obtain ⟨q, hq1, hq2⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := i.normalConeToBase) (g := g) (x := v) (y := z) hz.symm
  let e := asIso (AlgebraicGeometry.Scheme.Hom.normalConeToPullback hpb)
  let v' : i'.normalCone := e.inv q
  have hv' : e.hom v' = q := by
    simp [v']
  have hv'_img : (AlgebraicGeometry.Scheme.Hom.normalConeToPullback hpb ≫
      pullback.fst i.normalConeToBase g) v' = v := by
    change pullback.fst i.normalConeToBase g (e.hom v') = v
    rw [hv']
    exact hq1
  have hcomp : (AlgebraicGeometry.Scheme.Hom.normalConeToPullback hpb ≫
        pullback.fst i.normalConeToBase g) ≫ i.normalConeToBase ≫ i =
      i'.normalConeToBase ≫ i' ≫ o := by
    rw [hpb.w, Category.assoc, ← Category.assoc (pullback.fst _ _), pullback.condition,
      Category.assoc, ← Category.assoc (AlgebraicGeometry.Scheme.Hom.normalConeToPullback hpb),
      AlgebraicGeometry.Scheme.Hom.normalConeToPullback_snd]
  have h1 : TauCeti.topologicalKrullDimAt i'.normalCone v' = (d : WithBot ℕ∞) := by
    letI : i'.normalCone.Over (Spec (.of k)) :=
      OverClass.ofHom (i'.normalConeToBase ≫ i' ≫ (P' ↘ Spec (.of k)))
    haveI : LocallyOfFiniteType (i'.normalCone ↘ Spec (.of k)) := hBoth.2
    exact TauCeti.AlgebraicGeometry.topologicalKrullDimAt_eq_of_isPureDimensional k hConePure v'
  have h3 : TauCeti.topologicalKrullDimAt P' w' = (d : WithBot ℕ∞) := by
    exact TauCeti.AlgebraicGeometry.topologicalKrullDimAt_eq_of_isPureDimensional k hP'pure w'
  have h4 : TauCeti.topologicalKrullDimAt P' w' = TauCeti.topologicalKrullDimAt P w := by
    exact Topology.IsOpenEmbedding.topologicalKrullDimAt_eq
      (Scheme.Hom.isOpenEmbedding o) w'
  refine ⟨d, i'.normalCone, AlgebraicGeometry.Scheme.Hom.normalConeToPullback hpb ≫
    pullback.fst i.normalConeToBase g, v', hφ, hv'_img, h1, h4 ▸ h3, ?_⟩
  have h5 : (AlgebraicGeometry.Scheme.Hom.normalConeToPullback hpb ≫
        pullback.fst i.normalConeToBase g) ≫ i.normalConeToBase ≫ i ≫
          (P ↘ Spec (CommRingCat.of k)) =
      i'.normalConeToBase ≫ i' ≫ (P' ↘ Spec (.of k)) := by
    have h6 := congrArg (· ≫ (P ↘ Spec (CommRingCat.of k))) hcomp
    simp only [Category.assoc] at h6 ⊢
    exact h6
  rw [h5]
  exact hBoth.2

/-- The local dimension of the normal cone of a closed immersion `i : W ⟶ P` at a point `v`
over the point `i (i.normalConeToBase v)` of a scheme `P` smooth over a field equals the local
dimension of `P` at that point. -/
theorem normalCone_topologicalKrullDimAt {k : Type} [Field k] {W P : Scheme.{0}}
    [P.Over (Spec (CommRingCat.of k))]
    [Smooth (P ↘ Spec (CommRingCat.of k))]
    (i : W ⟶ P) [IsClosedImmersion i] (v : i.normalCone) :
    TauCeti.topologicalKrullDimAt i.normalCone v =
      TauCeti.topologicalKrullDimAt P (i (i.normalConeToBase v)) := by
  obtain ⟨d, C', φ, v', hφ, hv, h1, h2, -⟩ := exists_open_normalCone_chart (k := k) i v
  rw [h2, ← h1, ← hv]
  exact (Topology.IsOpenEmbedding.topologicalKrullDimAt_eq
    (Scheme.Hom.isOpenEmbedding φ) v').symm

/-- The normal cone of a closed immersion into a scheme smooth over a field is locally of finite
type over the field. -/
theorem normalCone_locallyOfFiniteType {k : Type} [Field k] {W P : Scheme.{0}}
    [P.Over (Spec (CommRingCat.of k))]
    [Smooth (P ↘ Spec (CommRingCat.of k))]
    (i : W ⟶ P) [IsClosedImmersion i] :
    LocallyOfFiniteType (i.normalConeToBase ≫ i ≫ (P ↘ Spec (CommRingCat.of k))) := by
  choose d C' φ v' hφ hv h1 h2 h3 using
    fun v : i.normalCone => exists_open_normalCone_chart (k := k) i v
  have : IsZariskiLocalAtSource @LocallyOfFiniteType :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType)
    (Scheme.Cover.mkOfCovers i.normalCone C' φ (fun v => ⟨v, v' v, hv v⟩) (fun v => hφ v))
    (fun v => h3 v)

end HodgeAtoms.Stack
