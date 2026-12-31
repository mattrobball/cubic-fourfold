module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false in
local notation "Site(" X ")" => AlgebraicSpaceEtaleObject (X).toSchPseudofunctor
local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- Base change of an étale object along a morphism of algebraic spaces. -/
theorem exists_etaleObject_pullback {X0 X0' : AlgSpace.{u}} (f : X0' ⟶ X0)
    (C : Site(ofAlgSpace X0)) (c : C.V ⟶ X0) (hc : C.v = ofPresheafHom c.hom) :
    ∃ (C' : Site(ofAlgSpace X0')) (c' : C'.V ⟶ X0') (φ : C'.V ⟶ C.V),
      C'.v = ofPresheafHom c'.hom ∧ IsPullback φ.hom c'.hom c.hom f.hom := by
  have hCet : IsRepresentableWith (HoldsViaSome @Etale) (ofPresheafHom c.hom) := hc ▸ C.isEtale
  let P : AlgSpace.{u} := ⟨pullback f.hom c.hom,
    isAlgebraicSpace_pullback _ _ X0'.property C.V.property X0.property⟩
  let c' : P ⟶ X0' := ObjectProperty.homMk (pullback.fst f.hom c.hom)
  let φ : P ⟶ C.V := ObjectProperty.homMk (pullback.snd f.hom c.hom)
  have hPB := IsPullback.of_hasPullback f.hom c.hom
  obtain ⟨_, _, hU⟩ := hCet
  have hP : IsRepresentableWith (HoldsViaSome @Etale)
      (show StackInGroupoids.Hom (ofAlgSpace P) (ofAlgSpace X0') from ofPresheafHom c'.hom) := by
    refine ⟨fun T => (ofAlgSpace P).isGroupoid T, fun T => (ofAlgSpace X0').isGroupoid T, ?_⟩
    intro T t
    let k := homOfStrongTrans t
    let tY : StackInGroupoids.Hom (schemeStack T) (ofAlgSpace X0) := ofPresheafHom (k ≫ f.hom)
    obtain ⟨R, hR⟩ := hU T tY
    obtain ⟨r, hr⟩ := R.exists_isPullback
    change IsPullback r R.toBase c.hom (k ≫ f.hom) at hr
    let l := hPB.lift (R.toBase ≫ k) r (by rw [Category.assoc]; exact hr.w.symm)
    have hLeft : IsPullback l R.toBase (pullback.fst f.hom c.hom) k := by
      apply IsPullback.of_right (h₁₂ := pullback.snd f.hom c.hom) (v₁₃ := c.hom) (h₂₂ := f.hom)
      · rw [hPB.lift_snd]; exact hr
      · exact hPB.lift_fst _ _ _
      · exact hPB.flip
    obtain ⟨R', e, he⟩ := exists_spaceRep_toBase_eq
      (m := (ofPresheafHom c'.hom : StackInGroupoids.Hom (ofAlgSpace P) (ofAlgSpace X0')))
      (t := t) R.isAlgebraicSpace hLeft
    refine ⟨R', ?_⟩
    have transfer {P Q : TauCeti.AlgebraicGeometry.SchemePresheaf.{u}} (e : P = Q)
        (q : Q ⟶ yoneda.obj T) :
        HoldsViaSome @Etale (eqToHom e ≫ q) ↔ HoldsViaSome @Etale q := by
      subst Q
      simp
    rw [he]
    exact (transfer e _).mpr hR
  exact ⟨⟨P, ofPresheafHom c'.hom, hP⟩, c', φ, rfl, hPB.flip⟩

/-- A commuting square of algebraic spaces gives a section pair. -/
theorem exists_spaceSectionPair {X0 X0' : AlgSpace.{u}} (f : X0' ⟶ X0)
    (hX : IsDeligneMumford (ofAlgSpace X0)) (hX' : IsDeligneMumford (ofAlgSpace X0'))
    (C : Site(ofAlgSpace X0)) (c : C.V ⟶ X0) (hc : C.v = ofPresheafHom c.hom)
    (C' : Site(ofAlgSpace X0')) (c' : C'.V ⟶ X0') (hc' : C'.v = ofPresheafHom c'.hom)
    (φ : C'.V ⟶ C.V) (h : φ.hom ≫ c.hom = c'.hom ≫ f.hom) :
    ∃ sp : ((sectionPairFunctor (SpaceMap f) hX hX').obj C).obj.obj (op C'), sp.1 = φ := by
  have hsp : (ofPresheafHom φ.hom).vcomp C.v = C'.v.vcomp (SpaceMap f) := by
    rw [hc, hc']
    refine strongTrans_eq_of_pt (fun T y => ?_)
    exact congrArg (fun m => m.app (op T) y.down.as) h
  exact ⟨Sigma.mk φ (eqToIso hsp), rfl⟩

end HodgeAtoms.Stack
