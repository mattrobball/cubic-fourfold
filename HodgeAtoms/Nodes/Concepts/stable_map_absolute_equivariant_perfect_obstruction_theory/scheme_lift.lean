module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change.api
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- The canonical lift of a cone into a 2-fibre product along a fiberwise-equivalence strong
transformation has the same representability properties as its first leg. This generalises the
identity case `isRepresentableWith_twoFibreProductLift_of_equiv` to an arbitrary target
`H ⟶ G` (rather than an endomorphism of `G`). -/
theorem isRepresentableWith_twoFibreProductLift_of_isEquivalence
    {F G H X : SchPseudofunctor.{0}} {P : BaseHomProperty.{0}}
    (f : F ⟶ G) (a : X ⟶ F) (b : X ⟶ H) (g : H ⟶ G)
    (hg : ∀ c : LocallyDiscrete Scheme.{0}ᵒᵖ, (g.app c).toFunctor.IsEquivalence)
    (h : a ≫ f ≅ b ≫ g) :
    IsRepresentableWith P (twoFibreProductLift f g a b h) ↔
      IsRepresentableWith P a := by
  classical
  let fst := TauCeti.Stack.twoFiberProduct.fst f g
  haveI : ∀ c : LocallyDiscrete Scheme.{0}ᵒᵖ, (fst.app c).toFunctor.IsEquivalence := by
    intro c
    have := hg c
    exact inferInstance
  have hiso : twoFibreProductLift f g a b h ≫ fst ≅ a :=
    TauCeti.Stack.twoFiberProduct.liftCompFst f g a b h
  let e : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct f g) F :=
    Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence fst
  have he : e.hom = fst := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom fst
  constructor
  · intro hL
    have hF : IsRepresentableWith P (twoFibreProductLift f g a b h ≫ e.hom) :=
      (isRepresentableWith_vcomp_equivalence_hom_iff P e _).mp hL
    rw [he] at hF
    exact isRepresentableWith_of_iso hiso hF
  · intro hA
    have hF : IsRepresentableWith P (twoFibreProductLift f g a b h ≫ fst) :=
      isRepresentableWith_of_iso hiso.symm hA
    rw [← he] at hF
    exact (isRepresentableWith_vcomp_equivalence_hom_iff P e _).mpr hF

/-- Any comparison of a smooth atlas over a scheme with the identity atlas of that scheme is a smooth atlas lift. -/
theorem isSmoothAtlasLift_schemeStack
    {B : StackInGroupoids.{0}} {S : Scheme.{0}}
    (h : StackInGroupoids.Hom B (schemeStack S))
    (aS : SmoothAtlas (schemeStack S).toSchPseudofunctor)
    (aB : SmoothAtlas B.toSchPseudofunctor)
    (ha : aS = schemeStackSmoothAtlas S)
    (k : aB.U ⟶ aS.U)
    (comm : ofPresheafHom (yoneda.map k) ≫ aS.map ≅ aB.map ≫ h) :
    IsSmoothAtlasLift h aS aB k comm := by
  subst ha
  have hg : ∀ c : LocallyDiscrete Scheme.{0}ᵒᵖ,
      ((schemeStackSmoothAtlas S).map.app c).toFunctor.IsEquivalence := by
    intro c
    obtain ⟨b⟩ := c
    obtain ⟨T⟩ := b
    exact (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp
      (schemeStackSmoothAtlas_map_isFiberwiseEquiv S) T
  refine (isSmoothAtlasLift_iff h (schemeStackSmoothAtlas S) aB k comm).mpr
    ⟨twoFibreProductLift h _ aB.map _ comm.symm,
     twoFibreProductLift_fstIso h _ aB.map _ comm.symm,
     twoFibreProductLift_sndIso h _ aB.map _ comm.symm,
     ?_, ?_, ?_⟩
  · apply Iso.ext
    have := subsingleton_strongTrans_hom_schemeStack (C := aB.U) (T := S)
      (ofPresheafHom (yoneda.map k) ≫ (schemeStackSmoothAtlas S).map) (aB.map ≫ h)
    exact Subsingleton.elim _ _
  · exact (isRepresentableWith_twoFibreProductLift_of_isEquivalence h aB.map
      (ofPresheafHom (yoneda.map k)) _ hg comm.symm).mpr aB.isSmooth
  · exact (isRepresentableWith_twoFibreProductLift_of_isEquivalence h aB.map
      (ofPresheafHom (yoneda.map k)) _ hg comm.symm).mpr aB.isSurjective

end HodgeAtoms.Stack
