module
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_affineLift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_refineCell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_refineAtlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
local notation "sm(" f ";" X "," Y ")" => (id (α := St[schemeStack X] ⟶ St[schemeStack Y]) (schemeStackMap f))

/-- Refine two étale charts by a common affine chart, retaining the prescribed
comparison on a pointed étale neighborhood of the test. -/
theorem bigJFixed_test_refine {Z : StackInGroupoids.{0}} (hZ : IsDeligneMumford Z)
    {T T₁ S : Scheme.{0}} (t : St[schemeStack T] ⟶ St[Z]) (t₁ : St[schemeStack T₁] ⟶ St[Z])
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (ht₁ : IsRepresentableWith (HoldsViaSome @Etale) t₁)
    (u : S ⟶ T) (v : S ⟶ T₁) (β : sm(u;S,T) ≫ t ≅ sm(v;S,T₁) ≫ t₁) (x : S) :
    ∃ (R A : CommRingCat.{0}) (e : Spec A ⟶ S) (r : Spec R ⟶ T) (s : Spec R ⟶ T₁)
      (δ : Spec A ⟶ Spec R), Etale e ∧ x ∈ Set.range e ∧ Etale r ∧ Etale s ∧
      δ ≫ r = e ≫ u ∧ δ ≫ s = e ≫ v ∧
      ∃ γ : sm(r;Spec R,T) ≫ t ≅ sm(s;Spec R,T₁) ≫ t₁,
      ∀ W (z : St[schemeStack (Spec A)].obj W)
        (b₁ : ((schemeStackMap r).app W).toFunctor.obj (((schemeStackMap δ).app W).toFunctor.obj z) ⟶
          ((schemeStackMap u).app W).toFunctor.obj (((schemeStackMap e).app W).toFunctor.obj z))
        (b₂ : ((schemeStackMap s).app W).toFunctor.obj (((schemeStackMap δ).app W).toFunctor.obj z) ⟶
          ((schemeStackMap v).app W).toFunctor.obj (((schemeStackMap e).app W).toFunctor.obj z)),
        cellAt γ.hom W (((schemeStackMap δ).app W).toFunctor.obj z) ≫ (t₁.app W).toFunctor.map b₂ =
          (t.app W).toFunctor.map b₁ ≫ cellAt β.hom W (((schemeStackMap e).app W).toFunctor.obj z) := by
  obtain ⟨F,f,f₁,V,c,d,d₁,hcart,hcE,hcS,hd,hd₁,hdE,hd₁E⟩ := bigJFixed_test_refineAtlas hZ t t₁ ht ht₁
  obtain ⟨χ,hχ⟩ := exists_twoCartesianCell hcart
  obtain ⟨l,a,b,H⟩ := exists_lift_of_withCell hχ sm(u;S,T) sm(v;S,T₁) β
  obtain ⟨R,A,i,e,δ,hi,he,hx,⟨E⟩⟩ := bigJFixed_test_affineLift c hcE hcS l x
  have hr : (sm(i;Spec R,V) ≫ c) ≫ f = sm(i ≫ d;Spec R,T) := by
    change ((schemeStackMap i).vcomp c).vcomp f = schemeStackMap (i ≫ d)
    rw [strongTrans_vcomp_assoc, hd, schemeStackMap_comp_eq]
  have hs : (sm(i;Spec R,V) ≫ c) ≫ f₁ = sm(i ≫ d₁;Spec R,T₁) := by
    change ((schemeStackMap i).vcomp c).vcomp f₁ = schemeStackMap (i ≫ d₁)
    rw [strongTrans_vcomp_assoc, hd₁, schemeStackMap_comp_eq]
  obtain ⟨γ,G⟩ := bigJFixed_test_refineCell (A := F) (R := schemeStack (Spec R))
    (T := schemeStack (Spec A)) (S := schemeStack S) (a := sm(i;Spec R,V) ≫ c)
    (δ := sm(δ;Spec A,Spec R)) (e := sm(e;Spec A,S)) χ β a b H E hr hs
  obtain ⟨m,n,-⟩ := G ⟨op (Spec A)⟩ (ULift.up (Discrete.mk (𝟙 (Spec A))))
  rw [schemeStackMap_def, schemeStackMap_def, schemeStackMap_def, schemeStackMap_def] at m
  rw [schemeStackMap_def, schemeStackMap_def, schemeStackMap_def, schemeStackMap_def] at n
  have hm : (𝟙 (Spec A) ≫ δ) ≫ i ≫ d = (𝟙 (Spec A) ≫ e) ≫ u := Discrete.eq_of_hom m
  have hn : (𝟙 (Spec A) ≫ δ) ≫ i ≫ d₁ = (𝟙 (Spec A) ≫ e) ≫ v := Discrete.eq_of_hom n
  refine ⟨R,A,e,i ≫ d,i ≫ d₁,δ,he,hx,inferInstance,inferInstance,by simpa using hm,
    by simpa using hn,γ,?_⟩
  intro W z b₁ b₂
  obtain ⟨m,n,eq⟩ := G W z
  have hm' : m = b₁ := Discrete.hom_eq (X := _) (Y := _)
  have hn' : n = b₂ := Discrete.hom_eq (X := _) (Y := _)
  erw [← hm', ← hn', eq]
  rfl

end HodgeAtoms.Stack
