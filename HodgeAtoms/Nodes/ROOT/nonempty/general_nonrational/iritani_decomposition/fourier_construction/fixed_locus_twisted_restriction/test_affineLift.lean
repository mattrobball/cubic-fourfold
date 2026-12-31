module
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.atlas_local_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
local notation "sm(" f ";" X "," Y ")" => (id (α := St[schemeStack X] ⟶ St[schemeStack Y]) (schemeStackMap f))

/-- Lift a test through an étale atlas with affine neighborhoods on both sides. -/
theorem bigJFixed_test_affineLift {W : StackInGroupoids.{0}} {V S : Scheme.{0}}
    (c : StackInGroupoids.Hom (schemeStack V) W)
    (hcE : IsRepresentableWith (HoldsViaSome @Etale) c)
    (hcS : IsRepresentableWith (HoldsViaSome @Surjective) c)
    (l : StackInGroupoids.Hom (schemeStack S) W) (x : S) :
    ∃ (R T : CommRingCat.{0}) (i : Spec R ⟶ V) (e : Spec T ⟶ S) (δ : Spec T ⟶ Spec R),
      IsOpenImmersion i ∧ Etale e ∧ x ∈ Set.range e ∧
      Nonempty (sm(δ;Spec T,Spec R) ≫ (sm(i;Spec R,V) ≫ c) ≅ sm(e;Spec T,S) ≫ l) := by
  obtain ⟨A,v,u,-,hv,⟨y,hy⟩,⟨η⟩⟩ := exists_affine_etale_lift_through_atlas c hcE hcS l x
  obtain ⟨R,i,hi,hm,-⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (X := V) (x := u y) (U := ⊤) (by simp)
  obtain ⟨T,j,hj,⟨z,hz⟩,hle⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (X := A) (x := y) (U := u ⁻¹ᵁ i.opensRange) hm
  have h : Set.range (j ≫ u) ⊆ Set.range i := by
    rintro _ ⟨w,rfl⟩
    exact hle ⟨w,rfl⟩
  let δ := IsOpenImmersion.lift i (j ≫ u) h
  refine ⟨R,T,i,j ≫ v,δ,hi,inferInstance,⟨z,(congrArg v hz).trans hy⟩,?_⟩
  have E : sm(δ;Spec T,Spec R) ≫ sm(i;Spec R,V) = sm(j;Spec T,A) ≫ sm(u;A,V) := by
    change (schemeStackMap δ).vcomp (schemeStackMap i) = (schemeStackMap j).vcomp (schemeStackMap u)
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, IsOpenImmersion.lift_fac]
  have E' : sm(j;Spec T,A) ≫ sm(v;A,S) = sm(j ≫ v;Spec T,S) := (schemeStackMap_comp_eq j v).symm
  have η' : sm(u;A,V) ≫ c ≅ sm(v;A,S) ≫ l := η.symm
  exact ⟨(α_ sm(δ;Spec T,Spec R) sm(i;Spec R,V) c).symm ≪≫ (eqToIso E ▷ᵢ c) ≪≫
    (α_ sm(j;Spec T,A) sm(u;A,V) c) ≪≫ (sm(j;Spec T,A) ◁ᵢ η') ≪≫
    (α_ sm(j;Spec T,A) sm(v;A,S) l).symm ≪≫ (eqToIso E' ▷ᵢ l)⟩

end HodgeAtoms.Stack
