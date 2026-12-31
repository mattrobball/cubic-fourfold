module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.pullback_is_algebraic_space
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement.etale_atlas_base_change

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

/-- **Algebraic spaces over a field are flat.** Every map from an algebraic space to the spectrum of a
field is representable and flat. -/
theorem isRepresentableWith_flat_of_field {K : Type} [Field K] (V : AlgSpace.{0})
    (h : StackInGroupoids.Hom (ofAlgSpace V) (schemeStack (Spec (CommRingCat.of K)))) :
    IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) h := by
  refine ⟨(ofAlgSpace V).isGroupoid, (schemeStack (Spec (CommRingCat.of K))).isGroupoid, ?_⟩
  intro T t
  let Y : AlgSpace.{0} := AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))
  let φ : V.obj ⟶ Y.obj := homOfStrongTrans h
  let ψ : yoneda.obj T ⟶ Y.obj := homOfStrongTrans t
  obtain ⟨U, a, ha⟩ := V.property.exists_etaleAtlas
  set u : U ⟶ Spec (CommRingCat.of K) := yoneda.preimage (a ≫ φ) with hu
  set τ : T ⟶ Spec (CommRingCat.of K) := yoneda.preimage ψ with hτ
  have eu : yoneda.map u = a ≫ φ := by simp [hu]
  have eτ : yoneda.map τ = ψ := by simp [hτ]
  have : Flat u := inferInstance
  let s : yoneda.obj (pullback u τ) ⟶ pullback φ ψ :=
    pullback.lift (yoneda.map (pullback.fst u τ) ≫ a) (yoneda.map (pullback.snd u τ)) (by
      simp only [Category.assoc, ← eu, ← eτ, ← Functor.map_comp, pullback.condition])
  have hs_fst : s ≫ pullback.fst φ ψ = yoneda.map (pullback.fst u τ) ≫ a :=
    pullback.lift_fst _ _ _
  have hs_snd : s ≫ pullback.snd φ ψ = yoneda.map (pullback.snd u τ) :=
    pullback.lift_snd _ _ _
  have hcomp : IsPullback (yoneda.map (pullback.fst u τ)) (s ≫ pullback.snd φ ψ) (a ≫ φ) ψ := by
    rw [hs_snd, ← eu, ← eτ]
    exact (IsPullback.of_hasPullback u τ).map yoneda
  have hA : IsPullback (yoneda.map (pullback.fst u τ)) s a (pullback.fst φ ψ) :=
    (IsPullback.paste_vert_iff (IsPullback.of_hasPullback φ ψ) (by rw [hs_fst])).mp hcomp
  let πPb : EtalePresentation (pullback φ ψ) :=
    ⟨pullback u τ, s, etaleAtlas_baseChange hA ha⟩
  have hflat_snd : Flat (pullback.snd u τ) := inferInstance
  have hholds : HoldsViaSome @Flat (pullback.snd φ ψ) := by
    refine ⟨πPb, ?_⟩
    rw [hs_snd]
    simpa using hflat_snd
  obtain ⟨R, eR, htoBase⟩ := exists_spaceRep_toBase_eq (X := V) (Y := Y) (m := h) (t := t)
    (pullback_is_algebraic_space V.property Y.property φ T ψ) (IsPullback.of_hasPullback φ ψ)
  refine ⟨R, ?_⟩
  rw [htoBase]
  obtain ⟨π, hπ⟩ := hholds
  exact ⟨⟨π.U, π.a ≫ eqToHom eR.symm, π.isEtaleAtlas.comp_iso (eqToIso eR).symm⟩, by
    simpa [Category.assoc] using hπ⟩

end HodgeAtoms.Stack
