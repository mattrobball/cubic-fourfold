module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.algebraic_space_etale_site
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_hom_ext
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.hom_comp.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Every affine étale object of the scheme stack `h_T` is a scheme étale chart: it is
isomorphic to `schemeEtaleObj T e` for an étale morphism `e : S ⟶ T` with `S` affine. -/
theorem exists_schemeEtaleObj_iso_of_isAffineEtaleObject {T : Scheme.{u}}
    (W0 : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor)
    (hW0 : IsAffineEtaleObject W0) :
    ∃ (S : Scheme.{u}) (hS : IsAffine S) (e : S ⟶ T) (_ : Etale e),
      Nonempty (W0 ≅ schemeEtaleObj T e) := by
  obtain ⟨S, hS, ⟨eS⟩⟩ := (isAffineEtaleObject_iff W0).mp hW0
  obtain ⟨φ0, hφ0, e0, he0φ⟩ :=
    (algebraicSpace_etaleSite_comparison (AlgSpace.ofScheme.obj T)).1 W0
  let e : S ⟶ T := yoneda.preimage (eS.inv ≫ φ0).hom
  have heφ : AlgSpace.ofScheme.map e = eS.inv ≫ φ0 := by
    apply (ObjectProperty.fullyFaithfulι _).map_injective
    show (AlgSpace.ofScheme.map e).hom = (eS.inv ≫ φ0).hom
    simp only [AlgSpace.ofScheme_map_hom, CategoryTheory.Functor.map_comp]
    exact yoneda.map_preimage (eS.inv ≫ φ0).hom
  have h1 : IsEtaleSpaceHom (AlgSpace.ofScheme.map e) := by
    rw [heφ]
    exact isEtaleSpaceHom_comp eS.inv φ0 (iso_isEtaleSpaceHom eS.symm) hφ0
  have heEtale : Etale e := ((schemeEtaleComparison T).2.1 S e).2 h1
  haveI : Etale e := heEtale
  refine ⟨S, hS, e, heEtale, ?_⟩
  have hBv : (schemeEtaleObj T e).v =
      HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map e).hom := rfl
  have hcomp1 : eS.hom ≫ AlgSpace.ofScheme.map e = φ0 := by
    rw [heφ, ← Category.assoc, Iso.hom_inv_id, CategoryTheory.Category.id_comp]
  have hcomp2 : eS.inv ≫ φ0 = AlgSpace.ofScheme.map e := heφ.symm
  obtain ⟨-, hex1⟩ := (algebraicSpace_etaleSite_comparison (AlgSpace.ofScheme.obj T)).2
    ⟨W0.V, HodgeAtoms.Stack.ofPresheafHom φ0.hom, (isEtaleSpaceHom_iff φ0).1 hφ0⟩
    (schemeEtaleObj T e) φ0 (AlgSpace.ofScheme.map e) rfl hBv
  obtain ⟨f1, hf1, -⟩ := hex1 eS.hom hcomp1
  obtain ⟨-, hex2⟩ := (algebraicSpace_etaleSite_comparison (AlgSpace.ofScheme.obj T)).2
    (schemeEtaleObj T e)
    ⟨W0.V, HodgeAtoms.Stack.ofPresheafHom φ0.hom, (isEtaleSpaceHom_iff φ0).1 hφ0⟩
    (AlgSpace.ofScheme.map e) φ0 hBv rfl
  obtain ⟨g1, hg1, -⟩ := hex2 eS.inv hcomp2
  have he0inv : e0.inv.φ = 𝟙 W0.V := by
    have h1 : e0.inv.φ ≫ e0.hom.φ = (e0.inv ≫ e0.hom).φ :=
      (EtaleSiteHom.comp_φ e0.inv e0.hom).symm
    have h2 : (e0.inv ≫ e0.hom).φ = 𝟙 W0.V := by
      have hinv : e0.inv ≫ e0.hom = 𝟙 _ := Iso.inv_hom_id e0
      rw [hinv]
      rfl
    rw [he0φ, CategoryTheory.Category.comp_id, h2] at h1
    exact h1
  refine ⟨⟨e0.hom ≫ f1, g1 ≫ e0.inv, ?_, ?_⟩⟩
  · apply schemeEtaleHom_ext T
    show e0.hom.φ ≫ f1.φ ≫ g1.φ ≫ e0.inv.φ = 𝟙 W0.V
    rw [hf1, hg1, he0φ, he0inv]
    calc (𝟙 W0.V) ≫ eS.hom ≫ eS.inv ≫ 𝟙 W0.V
        = eS.hom ≫ eS.inv ≫ 𝟙 W0.V := by
          rw [CategoryTheory.Category.id_comp]
      _ = eS.hom ≫ eS.inv := by
          rw [CategoryTheory.Category.comp_id]
      _ = 𝟙 W0.V := Iso.hom_inv_id eS
  · apply schemeEtaleHom_ext T
    show g1.φ ≫ e0.inv.φ ≫ e0.hom.φ ≫ f1.φ = 𝟙 (schemeEtaleObj T e).V
    rw [hf1, hg1, he0φ, he0inv]
    exact (show eS.inv ≫ 𝟙 W0.V ≫ 𝟙 W0.V ≫ eS.hom = eS.inv ≫ eS.hom from by
      rw [CategoryTheory.Category.id_comp, CategoryTheory.Category.id_comp]).trans
      (Iso.inv_hom_id eS)

/-- A morphism between scheme étale charts is the chart morphism of a morphism of schemes
over `T`. -/
theorem exists_scheme_hom_comp_of_schemeEtaleObj_hom {T SU SV : Scheme.{u}}
    {eU : SU ⟶ T} [Etale eU] {eV : SV ⟶ T} [Etale eV]
    (a : schemeEtaleObj T eV ⟶ schemeEtaleObj T eU) :
    ∃ c : SV ⟶ SU, c ≫ eU = eV ∧ EtaleSiteHom.φ a = AlgSpace.ofScheme.map c := by
  have hAv : (schemeEtaleObj T eV).v =
      HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map eV).hom := rfl
  have hBv : (schemeEtaleObj T eU).v =
      HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map eU).hom := rfl
  obtain ⟨hcomp, -⟩ := (algebraicSpace_etaleSite_comparison (AlgSpace.ofScheme.obj T)).2
    (schemeEtaleObj T eV) (schemeEtaleObj T eU)
    (AlgSpace.ofScheme.map eV) (AlgSpace.ofScheme.map eU) hAv hBv
  have h := hcomp a
  refine ⟨yoneda.preimage (EtaleSiteHom.φ a).hom, ?_, ?_⟩
  · apply yoneda.map_injective
    have h2 : (EtaleSiteHom.φ a).hom ≫ yoneda.map eU = yoneda.map eV :=
      congrArg (fun φ => φ.hom) h
    rw [CategoryTheory.Functor.map_comp]
    exact (congrArg (· ≫ yoneda.map eU) (yoneda.map_preimage _)).trans h2
  · apply (ObjectProperty.fullyFaithfulι _).map_injective
    have h3 : (EtaleSiteHom.φ a).hom =
        (AlgSpace.ofScheme.map (yoneda.preimage (EtaleSiteHom.φ a).hom)).hom :=
      (yoneda.map_preimage _).symm
    exact h3

end HodgeAtoms.Stack
