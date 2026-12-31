module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_stack_diagonal
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation
import HodgeAtoms.Nodes.«def».stack_layer.relative_stack_diagonal_has_separated_unramified_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Diagonal

public section

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A section of a morphism is the base change of the diagonal of its target. -/
private theorem isPullback_section_diag {C : Type*} [Category* C] [HasBinaryProducts C] {T U : C}
    (s : T ⟶ U) (q : U ⟶ T) (hs : s ≫ q = 𝟙 T) :
    IsPullback s s (prod.lift (𝟙 U) (q ≫ s)) (diag U) := by
  refine ⟨⟨by ext <;> simp [reassoc_of% hs]⟩, ⟨PullbackCone.IsLimit.mk _ (fun c => c.fst ≫ q)
    (fun c => ?_) (fun c => ?_) (fun c m hm _ => ?_)⟩⟩
  · have h₁ := c.condition =≫ prod.fst
    have h₂ := c.condition =≫ prod.snd
    simp only [Category.assoc, prod.lift_fst, prod.lift_snd, Category.comp_id] at h₁ h₂
    rw [Category.assoc, h₂, h₁]
  · have h₂ := c.condition =≫ prod.snd
    simp only [Category.assoc, prod.lift_snd, Category.comp_id] at h₂
    rw [Category.assoc, h₂]
  · rw [← hm, Category.assoc, hs, Category.comp_id]

set_option quotPrecheck false in
/-- The property of the diagonal of an algebraic space used below. -/
local notation "monoLFT" => (@LocallyOfFiniteType.{0} ⊓ @LocallyQuasiFinite.{0} ⊓
  @IsSeparated.{0} ⊓ MorphismProperty.monomorphisms Scheme.{0})

/-- If an algebraic space over `T` has an étale chart which is unramified over `T`, then so does
every subspace embedded by a representable monomorphism locally of finite type. -/
private theorem holdsViaSome_unramified_comp_of_mono {F G : SchemePresheaf.{0}} {T : Scheme.{0}}
    (i : F ⟶ G) (q : G ⟶ yoneda.obj T) (hi : MorphismProperty.presheaf monoLFT i)
    (π : EtalePresentation G)
    (hfu : FormallyUnramified (yoneda.preimage (π.a ≫ q)))
    (hlft : LocallyOfFiniteType (yoneda.preimage (π.a ≫ q))) :
    HoldsViaSome (@FormallyUnramified ⊓ @LocallyOfFiniteType) (i ≫ q) := by
  let k := hi.rep.fst π.a
  have H := (hi.rep.isPullback π.a).flip
  have he :=
    (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) @Etale).of_isPullback
      H π.isEtaleAtlas.etale
  have hsurj :=
    (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) @Surjective).of_isPullback
      H π.isEtaleAtlas.surjective
  have hprop := hi.property_snd π.a
  have hlftI : LocallyOfFiniteType (hi.rep.snd π.a) := hprop.1.1.1
  have hmono : Mono (hi.rep.snd π.a) := hprop.2
  have hImm : Unramified (hi.rep.snd π.a) := Unramified.of_mono _
  have hchart : Unramified (yoneda.preimage (π.a ≫ q)) :=
    { toLocallyOfFiniteType := hlft, toFormallyUnramified := hfu }
  have hw : k ≫ i = yoneda.map (hi.rep.snd π.a) ≫ π.a := (hi.rep.isPullback π.a).w
  have hmorph : k ≫ i ≫ q =
      yoneda.map (hi.rep.snd π.a ≫ yoneda.preimage (π.a ≫ q)) := by
    rw [← Category.assoc, hw, Category.assoc, Functor.map_comp, yoneda.map_preimage]
  have hcomp : yoneda.preimage (k ≫ i ≫ q) =
      hi.rep.snd π.a ≫ yoneda.preimage (π.a ≫ q) := by
    rw [hmorph]
    exact Functor.preimage_map _
  have hfin : Unramified (yoneda.preimage (k ≫ i ≫ q)) := by
    rw [hcomp]
    exact MorphismProperty.comp_mem @Unramified _ _ hImm hchart
  exact ⟨⟨hi.rep.pullback π.a, k, he, hsurj⟩, hfin.toFormallyUnramified,
    hfin.toLocallyOfFiniteType⟩

/-- The relative diagonal of a morphism from a Deligne–Mumford stack to an algebraic stack is
representable, formally unramified and locally of finite type. -/
theorem relativeStackDiagonal_unramified_of_isDeligneMumford
    {X B : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (p : StackInGroupoids.Hom X B) :
    IsRepresentableWith (HoldsViaSome (@FormallyUnramified ⊓ @LocallyOfFiniteType))
      (relativeStackDiagonal p) := by
  refine (isRepresentableWith_iff _).mpr ⟨fun T => X.isGroupoid T,
    fun T => twoFibreProduct_isGroupoid.{0, 1} p p
      (fun T => X.isGroupoid T) (fun T => X.isGroupoid T) T, fun T t => ?_⟩
  obtain ⟨eA, eB, he⟩ := Classical.choose_spec
    ((twoFibreProduct_universal.{0, 1} p p X.toSchPseudofunctor).1 (𝟙 _) (𝟙 _) (Iso.refl _))
  simp only [Iso.refl_hom, Category.comp_id] at he
  obtain ⟨R, S, U, m, s, i, -, hm, hs, hpb⟩ :=
    relativeDiagonalTest_isomPullback hX.isAlgebraicStack hB p (relativeStackDiagonal.{0, 1} p)
      eA eB he T t
  have hU : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace U.isomSpace :=
    relativeDiagonalTest_isomSpace_algebraic U
  have hstable : (MorphismProperty.presheaf monoLFT).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) monoLFT
  have hsP : MorphismProperty.presheaf monoLFT s :=
    hstable.of_isPullback (isPullback_section_diag s U.isomToBase hs).flip
      hU.diagonal_locallyQuasiFinite
  have hiP : MorphismProperty.presheaf monoLFT i := hstable.of_isPullback hpb.flip hsP
  have hi : i ≫ S.isomToBase = R.toBase := by
    rw [← hm, ← Category.assoc, hpb.w, Category.assoc, hs, Category.comp_id]
  obtain ⟨π, hfu, hlft⟩ := unramified_diagonal_of_dm X hX T _ _ S
  exact ⟨R, hi ▸ holdsViaSome_unramified_comp_of_mono i S.isomToBase hiP π hfu hlft⟩

end HodgeAtoms.Stack
