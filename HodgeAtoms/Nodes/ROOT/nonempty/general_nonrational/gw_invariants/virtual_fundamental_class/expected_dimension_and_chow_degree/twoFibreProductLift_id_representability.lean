module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

theorem isRepresentableWith_twoFibreProductLift_id_iff
    {F G X : SchPseudofunctor.{0}} {P : BaseHomProperty.{0}}
    (f : F ⟶ G) (a : X ⟶ F) (b : X ⟶ G)
    (h : a ≫ f ≅ b ≫ 𝟙 G) :
    IsRepresentableWith P (twoFibreProductLift f (𝟙 G) a b h) ↔
      IsRepresentableWith P a := by
  classical
  let fst := TauCeti.Stack.twoFiberProduct.fst f (𝟙 G)
  haveI : ∀ c : LocallyDiscrete Scheme.{0}ᵒᵖ,
      ((𝟙 G : G ⟶ G).app c).toFunctor.IsEquivalence :=
    fun c => inferInstanceAs (𝟭 _).IsEquivalence
  haveI : ∀ c : LocallyDiscrete Scheme.{0}ᵒᵖ, (fst.app c).toFunctor.IsEquivalence :=
    fun c => inferInstance
  let e : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct f (𝟙 G)) F :=
    Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence fst
  have he : e.hom = fst := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom fst
  have hiso : twoFibreProductLift f (𝟙 G) a b h ≫ fst ≅ a :=
    TauCeti.Stack.twoFiberProduct.liftCompFst f (𝟙 G) a b h
  constructor
  · intro hL
    have hF : IsRepresentableWith P (twoFibreProductLift f (𝟙 G) a b h ≫ e.hom) :=
      (isRepresentableWith_vcomp_equivalence_hom_iff P e _).mp hL
    rw [he] at hF
    exact isRepresentableWith_of_iso hiso hF
  · intro hA
    have hF : IsRepresentableWith P (twoFibreProductLift f (𝟙 G) a b h ≫ fst) :=
      isRepresentableWith_of_iso hiso.symm hA
    rw [← he] at hF
    exact (isRepresentableWith_vcomp_equivalence_hom_iff P e _).mpr hF

end HodgeAtoms.Stack
