module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Functor
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.HomotopyEquiv
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.CategoryTheory
open TauCeti.SymmetricAlgebra (homogeneousSubmodule)
open Opposite TopologicalSpace
open CategoryTheory.Limits

namespace HodgeAtoms

universe u

local notation "pc[" x "]" =>
  (@Ideal.primeCompl _ _ (HomogeneousIdeal.toIdeal (ProjectiveSpectrum.asHomogeneousIdeal x))
    (ProjectiveSpectrum.isPrime x))

/-- The degree-`n` Čech cocycle of the top class pulls back to the degree-`n` Čech cocycle of the
top class: on every product chart, the pulled-back cocycle and the primed cocycle act as
multiplication by `1/(x'_0⋯x'_n)`, transported along the canonical reindexing of the product. -/
theorem projectiveSpaceTopCechCocycle_pullback {R M R' M' : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] [CommRing R'] [AddCommGroup M'] [Module R' M'] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M)
    (b' : Module.Basis (ULift.{u} (Fin (n + 1))) R' M') (_φ : R →+* R')
    (ψ : homogeneousSubmodule R M →+*ᵍ homogeneousSubmodule R' M')
    (hψ : HomogeneousIdeal.irrelevant (homogeneousSubmodule R' M') ≤
      HomogeneousIdeal.map ψ (HomogeneousIdeal.irrelevant (homogeneousSubmodule R M)))
    (hψb : ∀ j, ψ (SymmetricAlgebra.ι R M (b j)) = SymmetricAlgebra.ι R' M' (b' j))
    (z : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ ((TauCeti.CategoryTheory.strictMonoCechComplexFunctor ((fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i))))).obj ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))).obj).X n)
    (hzval : ∀ (a : {a : Fin (n + 1) → ULift.{u} (Fin (n + 1)) // StrictMono a})
      (x : (∏ᶜ fun j ↦ Proj.basicOpen (homogeneousSubmodule R M)
          (SymmetricAlgebra.ι R M (b (a.val j))) : (Proj (homogeneousSubmodule R M)).Opens))
      (hx : (∏ i, SymmetricAlgebra.ι R M (b i)) ∈ pc[x.1]),
      (((strictMonoCechComplexπ ((fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))) ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))).obj a) (z (ULift.up 1))).val x : Localization pc[x.1]) =
        Localization.mk 1 (⟨_, hx⟩ : pc[x.1]))
    (z' : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ ((TauCeti.CategoryTheory.strictMonoCechComplexFunctor (fun i => (Proj.map ψ hψ) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))).obj ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj).X n)
    (hzval' : ∀ (a : {a : Fin (n + 1) → ULift.{u} (Fin (n + 1)) // StrictMono a})
      (x : (∏ᶜ fun j ↦ (Proj.map ψ hψ) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R M)
          (SymmetricAlgebra.ι R M (b (a.val j))) : (Proj (homogeneousSubmodule R' M')).Opens))
      (hx : (∏ i, SymmetricAlgebra.ι R' M' (b' i)) ∈ pc[x.1]),
      (((strictMonoCechComplexπ (fun i => (Proj.map ψ hψ) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i))) ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj a) (z' (ULift.up 1))).val x : Localization pc[x.1]) =
        Localization.mk 1 (⟨_, hx⟩ : pc[x.1])) :
    z ≫ ((TauCeti.CategoryTheory.fromStrictMonoCechComplex ((fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i))))).app ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))).obj).f n ≫
        ((cechComplexFunctor ((fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i))))).map ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).map
          ((Scheme.Modules.pullbackPushforwardAdjunction (Proj.map ψ hψ)).homEquiv _ _
            (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))))).hom).f n ≫
        (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map (Proj.map ψ hψ).base) ((fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))) ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj
          (fun _ _ ↦ inferInstance)).inv.f n =
      z' ≫ ((TauCeti.CategoryTheory.fromStrictMonoCechComplex (fun i => (Proj.map ψ hψ) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))).app ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj).f n := by
  classical
  -- products of standard basic opens are basic opens of products
  have hprod (s : Finset (ULift.{u} (Fin (n + 1)))) : (∏ i ∈ s, SymmetricAlgebra.ι R M (b i)) ∈ (homogeneousSubmodule R M) s.card := by
    simpa using SetLike.prod_mem_graded (homogeneousSubmodule R M) (fun _ ↦ 1) (fun i ↦ SymmetricAlgebra.ι R M (b i)) (F := s)
      (fun i _ ↦ TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M _)
  have hprod' (s : Finset (ULift.{u} (Fin (n + 1)))) : (∏ i ∈ s, SymmetricAlgebra.ι R' M' (b' i)) ∈ (homogeneousSubmodule R' M') s.card := by
    simpa using SetLike.prod_mem_graded (homogeneousSubmodule R' M') (fun _ ↦ 1) (fun i ↦ SymmetricAlgebra.ι R' M' (b' i)) (F := s)
      (fun i _ ↦ TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R' M' _)
  have hopen (s : Finset (ULift.{u} (Fin (n + 1)))) :
      Proj.basicOpen (homogeneousSubmodule R M) (∏ i ∈ s, SymmetricAlgebra.ι R M (b i)) =
        s.inf (fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i))) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Proj.basicOpen_mul, ih, Finset.inf_insert]
  have hopen' (s : Finset (ULift.{u} (Fin (n + 1)))) :
      Proj.basicOpen (homogeneousSubmodule R' M') (∏ i ∈ s, SymmetricAlgebra.ι R' M' (b' i)) =
        s.inf fun i => Proj.basicOpen (homogeneousSubmodule R' M') (SymmetricAlgebra.ι R' M' (b' i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Proj.basicOpen_mul, ih, Finset.inf_insert]
  -- the map of the two full-intersection products is an isomorphism; the sign is a unit
  have hmap_prod : ∀ s : Finset (ULift.{u} (Fin (n + 1))),
      ψ (∏ i ∈ s, SymmetricAlgebra.ι R M (b i)) = ∏ i ∈ s, ψ (SymmetricAlgebra.ι R M (b i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.prod_empty, GradedRingHom.map_one]
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha,
        GradedRingHom.map_mul, ih]
  have hq_prod : ψ (∏ i : ULift.{u} (Fin (n + 1)), SymmetricAlgebra.ι R M (b i)) =
      ∏ i : ULift.{u} (Fin (n + 1)), SymmetricAlgebra.ι R' M' (b' i) := by
    exact (hmap_prod Finset.univ).trans (Finset.prod_congr rfl (fun i _ ↦ hψb i))
  -- post-compose with the isomorphism `(TauCeti.CategoryTheory.cechComplexCompIso (Opens.map (Proj.map ψ hψ).base) ((fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))) ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj (fun _ _ ↦ inferInstance)).hom.f n` to cancel the `(TauCeti.CategoryTheory.cechComplexCompIso (Opens.map (Proj.map ψ hψ).base) ((fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))) ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj (fun _ _ ↦ inferInstance)).inv.f n` factor
  have hSI : ((TauCeti.CategoryTheory.cechComplexCompIso (Opens.map (Proj.map ψ hψ).base) ((fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))) ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj (fun _ _ ↦ inferInstance)).inv).f n ≫ ((TauCeti.CategoryTheory.cechComplexCompIso (Opens.map (Proj.map ψ hψ).base) ((fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))) ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj (fun _ _ ↦ inferInstance)).hom).f n = 𝟙 _ := by
    have h := Iso.inv_hom_id (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map (Proj.map ψ hψ).base) ((fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))) ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj (fun _ _ ↦ inferInstance))
    have h' := congrArg (fun t => (t.f n)) h
    rwa [HomologicalComplex.comp_f, HomologicalComplex.id_f] at h'
  have hSShom : ((TauCeti.CategoryTheory.cechComplexCompIso (Opens.map (Proj.map ψ hψ).base) ((fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))) ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj (fun _ _ ↦ inferInstance)).hom).f n ≫ ((TauCeti.CategoryTheory.cechComplexCompIso (Opens.map (Proj.map ψ hψ).base) ((fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))) ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj (fun _ _ ↦ inferInstance)).inv).f n = 𝟙 _ := by
    have h := Iso.hom_inv_id (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map (Proj.map ψ hψ).base) ((fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))) ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj (fun _ _ ↦ inferInstance))
    have h' := congrArg (fun t => (t.f n)) h
    rwa [HomologicalComplex.comp_f, HomologicalComplex.id_f] at h'
  have hτ : (Scheme.Modules.pullbackPushforwardAdjunction (Proj.map ψ hψ)).homEquiv _ _
      (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))) = Proj.twistingSheafMap ψ hψ (-(n + 1 : ℤ)) := by
    rw [CategoryTheory.Adjunction.homEquiv_unit]
    exact Proj.unit_app_comp_pushforward_map_pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))
  have hupEq (i : ULift.{u} (Fin (n + 1))) :
      (Proj.map ψ hψ) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)) =
        Proj.basicOpen (homogeneousSubmodule R' M') (SymmetricAlgebra.ι R' M' (b' i)) := by
    rw [Proj.map_preimage_basicOpen ψ hψ (SymmetricAlgebra.ι R M (b i)), hψb i]
  have hmain : (z ≫ (((TauCeti.CategoryTheory.fromStrictMonoCechComplex (fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))).app ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))).obj).f n)) ≫
        (((cechComplexFunctor ((fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i))))).map ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).map ((Scheme.Modules.pullbackPushforwardAdjunction (Proj.map ψ hψ)).homEquiv _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))))).hom).f n) =
      (z' ≫ (((TauCeti.CategoryTheory.fromStrictMonoCechComplex (fun i => (Proj.map ψ hψ) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))).app ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj).f n)) ≫
        (((TauCeti.CategoryTheory.cechComplexCompIso (Opens.map (Proj.map ψ hψ).base) ((fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))) ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj (fun _ _ ↦ inferInstance)).hom).f n) := by
    apply Pi.hom_ext
    intro bnd
    rename_i bnd
    by_cases hb : Function.Injective bnd
    · have hsurj : Function.Surjective bnd := by
        have h := Finite.surjective_of_injective (f := fun j ↦ (bnd j).down)
          (ULift.down_injective.comp hb)
        intro i
        obtain ⟨j, hj⟩ := h i.down
        exact ⟨j, ULift.down_injective hj⟩
      have hVq0 : (∏ᶜ fun j ↦ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b (bnd j)))) ≤
          Proj.basicOpen (homogeneousSubmodule R M) (∏ i : ULift.{u} (Fin (n + 1)), SymmetricAlgebra.ι R M (b i)) := by
        rw [hopen]
        apply Finset.le_inf
        intro i _
        obtain ⟨k, rfl⟩ := hsurj i
        exact (Limits.Pi.π (fun j ↦ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b (bnd j)))) k).le
      have hVq' : (Opens.map (Proj.map ψ hψ).base).obj (∏ᶜ fun j ↦ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b (bnd j)))) ≤
          Proj.basicOpen (homogeneousSubmodule R' M') (∏ i : ULift.{u} (Fin (n + 1)), SymmetricAlgebra.ι R' M' (b' i)) := by
        rw [hopen']
        apply Finset.le_inf
        intro i _
        obtain ⟨k, rfl⟩ := hsurj i
        exact le_trans
          (Quiver.Hom.le ((Opens.map (Proj.map ψ hψ).base).map
            (homOfLE (Quiver.Hom.le (Pi.π (fun j ↦ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b (bnd j)))) k)))))
          (le_of_eq (hupEq (bnd k)))
      have e1 : (((cechComplexFunctor ((fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i))))).map ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).map ((Scheme.Modules.pullbackPushforwardAdjunction (Proj.map ψ hψ)).homEquiv _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))))).hom).f n) ≫ Pi.π _ bnd = Pi.π _ bnd ≫ ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).map ((Scheme.Modules.pullbackPushforwardAdjunction (Proj.map ψ hψ)).homEquiv _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))))).hom.app (op (∏ᶜ fun j ↦ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b (bnd j))))) :=
        cechComplexFunctor_map_f_π (fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i))) ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))).obj ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).map ((Scheme.Modules.pullbackPushforwardAdjunction (Proj.map ψ hψ)).homEquiv _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))))).hom n bnd
      have e2 : (((TauCeti.CategoryTheory.cechComplexCompIso (Opens.map (Proj.map ψ hψ).base) ((fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))) ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj (fun _ _ ↦ inferInstance)).hom).f n) ≫ Pi.π _ bnd = Pi.π _ bnd ≫ ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj.map
          (Pi.lift fun j ↦ (Opens.map (Proj.map ψ hψ).base).map (Pi.π (fun j ↦ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b (bnd j)))) j)).op :=
        cechComplexCompIso_hom_f_π (Opens.map (Proj.map ψ hψ).base) (fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i))) ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj (fun _ _ ↦ inferInstance) n bnd
      have eL : (((TauCeti.CategoryTheory.fromStrictMonoCechComplex (fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))).app ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))).obj).f n) ≫
            Pi.π _ bnd =
          (-1 : ℤ) ^ (Finset.univ.inversions bnd).card •
            (TauCeti.CategoryTheory.strictMonoCechComplexπ (fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i))) ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))).obj
              ⟨bnd ∘ Tuple.sort bnd, Tuple.strictMono_comp_sort hb⟩ ≫
              ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))).obj.map (Pi.lift fun j ↦ Pi.π (fun j ↦ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b (bnd j)))) (Tuple.sort bnd j)).op) :=
        TauCeti.CategoryTheory.fromStrictMonoCechComplex_app_f_π (fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i))) ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))).obj n hb
      have eR : (((TauCeti.CategoryTheory.fromStrictMonoCechComplex (fun i => (Proj.map ψ hψ) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))).app ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj).f n) ≫
            Pi.π _ bnd =
          (-1 : ℤ) ^ (Finset.univ.inversions bnd).card •
            (TauCeti.CategoryTheory.strictMonoCechComplexπ (fun i => (Proj.map ψ hψ) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i))) ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj
              ⟨bnd ∘ Tuple.sort bnd, Tuple.strictMono_comp_sort hb⟩ ≫
              ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj.map (Pi.lift fun j ↦ Pi.π (fun j ↦ ((fun i => (Proj.map ψ hψ) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))) (bnd j)) (Tuple.sort bnd j)).op) :=
        TauCeti.CategoryTheory.fromStrictMonoCechComplex_app_f_π (fun i => (Proj.map ψ hψ) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i))) ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj n hb
      refine (Category.assoc (z ≫ (((TauCeti.CategoryTheory.fromStrictMonoCechComplex (fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))).app ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))).obj).f n)) (((cechComplexFunctor ((fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i))))).map ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).map ((Scheme.Modules.pullbackPushforwardAdjunction (Proj.map ψ hψ)).homEquiv _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))))).hom).f n) (Pi.π _ bnd)).trans ?_
      refine (Category.assoc z (((TauCeti.CategoryTheory.fromStrictMonoCechComplex (fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))).app ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))).obj).f n) ((((cechComplexFunctor ((fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i))))).map ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).map ((Scheme.Modules.pullbackPushforwardAdjunction (Proj.map ψ hψ)).homEquiv _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))))).hom).f n) ≫ Pi.π _ bnd)).trans ?_
      refine (congrArg (fun t => z ≫ ((((TauCeti.CategoryTheory.fromStrictMonoCechComplex (fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))).app ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))).obj).f n) ≫ t)) e1).trans ?_
      refine (congrArg (fun t => z ≫ t) (Category.assoc (((TauCeti.CategoryTheory.fromStrictMonoCechComplex (fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))).app ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))).obj).f n) (Pi.π _ bnd) (((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).map ((Scheme.Modules.pullbackPushforwardAdjunction (Proj.map ψ hψ)).homEquiv _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))))).hom.app (op (∏ᶜ fun j ↦ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b (bnd j))))))).symm).trans ?_
      refine (congrArg (fun t => z ≫ (t ≫ (((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).map ((Scheme.Modules.pullbackPushforwardAdjunction (Proj.map ψ hψ)).homEquiv _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))))).hom.app (op (∏ᶜ fun j ↦ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b (bnd j)))))))) eL).trans ?_
      refine (congrArg (fun t => z ≫ t) (Preadditive.zsmul_comp _ _ (n := _))).trans ?_
      refine (Preadditive.comp_zsmul _ _ (n := _)).trans ?_
      have Rchain : _ := (Category.assoc (z' ≫ (((TauCeti.CategoryTheory.fromStrictMonoCechComplex (fun i => (Proj.map ψ hψ) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))).app ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj).f n)) (((TauCeti.CategoryTheory.cechComplexCompIso (Opens.map (Proj.map ψ hψ).base) ((fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))) ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj (fun _ _ ↦ inferInstance)).hom).f n) (Pi.π _ bnd)).trans
        ((Category.assoc z' (((TauCeti.CategoryTheory.fromStrictMonoCechComplex (fun i => (Proj.map ψ hψ) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))).app ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj).f n) ((((TauCeti.CategoryTheory.cechComplexCompIso (Opens.map (Proj.map ψ hψ).base) ((fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))) ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj (fun _ _ ↦ inferInstance)).hom).f n) ≫ Pi.π _ bnd)).trans
        ((congrArg (fun t => z' ≫ ((((TauCeti.CategoryTheory.fromStrictMonoCechComplex (fun i => (Proj.map ψ hψ) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))).app ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj).f n) ≫ t)) e2).trans
        ((congrArg (fun t => z' ≫ t) (Category.assoc (((TauCeti.CategoryTheory.fromStrictMonoCechComplex (fun i => (Proj.map ψ hψ) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))).app ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj).f n) (Pi.π _ bnd) (((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj.map (Pi.lift fun j ↦ (Opens.map (Proj.map ψ hψ).base).map (Pi.π (fun j ↦ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b (bnd j)))) j)).op)).symm).trans
        ((congrArg (fun t => z' ≫ (t ≫ (((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj.map (Pi.lift fun j ↦ (Opens.map (Proj.map ψ hψ).base).map (Pi.π (fun j ↦ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b (bnd j)))) j)).op))) eR).trans
        ((congrArg (fun t => z' ≫ t) (Preadditive.zsmul_comp _ _ (n := _))).trans
          (Preadditive.comp_zsmul _ _ (n := _)))))))
      refine (congrArg (fun t => (-1 : ℤ) ^ (Finset.univ.inversions bnd).card • t) ?_).trans Rchain.symm
      -- the two section chains agree pointwise
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro x
      obtain ⟨k⟩ := x
      have hkk : (ULift.up k : ULift.{u, 0} ℤ) = k • (ULift.up 1 : ULift.{u, 0} ℤ) := by
        apply ULift.down_injective
        show k = (k • (ULift.up 1 : ULift.{u, 0} ℤ)).down
        rw [ULift.smul_down, smul_eq_mul, mul_one]
      rw [hkk, map_zsmul, map_zsmul]
      congr 1
      apply Proj.twistingSheaf.ext
      intro y
      erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
        AddCommGrpCat.hom_comp, AddCommGrpCat.hom_comp, AddCommGrpCat.hom_comp,
        AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
        ]
      simp only [AddMonoidHom.coe_comp, Function.comp_apply]
      -- the pullback–pushforward adjunction collapses to the twisting-sheaf comparison
      have hcollapse : ∀ t, ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).map ((Scheme.Modules.pullbackPushforwardAdjunction (Proj.map ψ hψ)).homEquiv _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))))).hom.app (op (∏ᶜ fun j ↦ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b (bnd j))))) t =
          Proj.twistingSheaf.comap ψ hψ Set.Subset.rfl t := by
        intro t
        rw [hτ]
        erw [TauCeti.AlgebraicGeometry.Scheme.Modules.toSheaf_map_hom,
          AlgebraicGeometry.Scheme.Modules.mapPresheaf_app, AlgebraicGeometry.Proj.twistingSheafMap_app]
        rfl
      erw [hcollapse, Proj.twistingSheaf.comap_apply]
      -- both sides now evaluate the two cocycle sections at the point `y`
      erw [Proj.twistingSheaf.res_apply]
      conv_rhs => erw [Proj.twistingSheaf.res_apply, Proj.twistingSheaf.res_apply]
      have hxp : (∏ i, SymmetricAlgebra.ι R M (b i)) ∈
          pc[ProjectiveSpectrum.comap ψ hψ y.val] := hVq0 y.2
      have hxp' : (∏ i, SymmetricAlgebra.ι R' M' (b' i)) ∈ pc[y.val] := hVq' y.2
      have hmem : (ProjectiveSpectrum.comap ψ hψ y.val) ∈
          ∏ᶜ fun j => Proj.basicOpen (homogeneousSubmodule R M)
            ((SymmetricAlgebra.ι R M) (b (bnd j))) := y.2
      have hL := hzval ⟨bnd ∘ Tuple.sort bnd, Tuple.strictMono_comp_sort hb⟩
          ((Pi.lift fun j => Pi.π (fun j => Proj.basicOpen (homogeneousSubmodule R M) ((SymmetricAlgebra.ι R M) (b (bnd j)))) ((Tuple.sort bnd) j))
            ⟨(ProjectiveSpectrum.comap ψ hψ) y.val, hmem⟩) hxp
      have hR := hzval' ⟨bnd ∘ Tuple.sort bnd, Tuple.strictMono_comp_sort hb⟩
          ((Pi.lift fun j => Pi.π (fun j => (Proj.map ψ hψ) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R M) ((SymmetricAlgebra.ι R M) (b (bnd j)))) ((Tuple.sort bnd) j))
            ((Pi.lift fun j => (Opens.map (Proj.map ψ hψ).base).map (Pi.π (fun j => Proj.basicOpen (homogeneousSubmodule R M) ((SymmetricAlgebra.ι R M) (b (bnd j)))) j)) y)) hxp'
      rw [hL, hR]
      erw [ProjectiveSpectrum.TwistingSheaf.localizationsMap_mk, map_one ψ]
      exact congrArg (Localization.mk 1) (Subtype.ext hq_prod)
    · have e1 : (((cechComplexFunctor ((fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i))))).map ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).map ((Scheme.Modules.pullbackPushforwardAdjunction (Proj.map ψ hψ)).homEquiv _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))))).hom).f n) ≫ Pi.π _ bnd = Pi.π _ bnd ≫ ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).map ((Scheme.Modules.pullbackPushforwardAdjunction (Proj.map ψ hψ)).homEquiv _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))))).hom.app (op (∏ᶜ fun j ↦ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b (bnd j))))) :=
        cechComplexFunctor_map_f_π (fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i))) ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))).obj ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).map ((Scheme.Modules.pullbackPushforwardAdjunction (Proj.map ψ hψ)).homEquiv _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))))).hom n bnd
      have e2 : (((TauCeti.CategoryTheory.cechComplexCompIso (Opens.map (Proj.map ψ hψ).base) ((fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))) ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj (fun _ _ ↦ inferInstance)).hom).f n) ≫ Pi.π _ bnd = Pi.π _ bnd ≫ ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj.map
          (Pi.lift fun j ↦ (Opens.map (Proj.map ψ hψ).base).map (Pi.π (fun j ↦ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b (bnd j)))) j)).op :=
        cechComplexCompIso_hom_f_π (Opens.map (Proj.map ψ hψ).base) (fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i))) ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj (fun _ _ ↦ inferInstance) n bnd
      have eL : (((TauCeti.CategoryTheory.fromStrictMonoCechComplex (fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))).app ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))).obj).f n) ≫
            Pi.π _ bnd = 0 :=
        TauCeti.CategoryTheory.fromStrictMonoCechComplex_app_f_π_of_not_injective (fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i))) ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))).obj n hb
      have eR : (((TauCeti.CategoryTheory.fromStrictMonoCechComplex (fun i => (Proj.map ψ hψ) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))).app ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj).f n) ≫
            Pi.π _ bnd = 0 :=
        TauCeti.CategoryTheory.fromStrictMonoCechComplex_app_f_π_of_not_injective (fun i => (Proj.map ψ hψ) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i))) ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj n hb
      refine (Category.assoc (z ≫ (((TauCeti.CategoryTheory.fromStrictMonoCechComplex (fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))).app ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))).obj).f n)) (((cechComplexFunctor ((fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i))))).map ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).map ((Scheme.Modules.pullbackPushforwardAdjunction (Proj.map ψ hψ)).homEquiv _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))))).hom).f n) (Pi.π _ bnd)).trans ?_
      refine (Category.assoc z (((TauCeti.CategoryTheory.fromStrictMonoCechComplex (fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))).app ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))).obj).f n) ((((cechComplexFunctor ((fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i))))).map ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).map ((Scheme.Modules.pullbackPushforwardAdjunction (Proj.map ψ hψ)).homEquiv _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))))).hom).f n) ≫ Pi.π _ bnd)).trans ?_
      refine (congrArg (fun t => z ≫ ((((TauCeti.CategoryTheory.fromStrictMonoCechComplex (fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))).app ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))).obj).f n) ≫ t)) e1).trans ?_
      refine (congrArg (fun t => z ≫ t) (Category.assoc (((TauCeti.CategoryTheory.fromStrictMonoCechComplex (fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))).app ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))).obj).f n) (Pi.π _ bnd) (((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).map ((Scheme.Modules.pullbackPushforwardAdjunction (Proj.map ψ hψ)).homEquiv _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))))).hom.app (op (∏ᶜ fun j ↦ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b (bnd j))))))).symm).trans ?_
      refine (congrArg (fun t => z ≫ (t ≫ (((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R M)).ringCatSheaf).map ((Scheme.Modules.pullbackPushforwardAdjunction (Proj.map ψ hψ)).homEquiv _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))))).hom.app (op (∏ᶜ fun j ↦ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b (bnd j)))))))) eL).trans ?_
      refine (congrArg (fun t => z ≫ t) CategoryTheory.Limits.zero_comp).trans ?_
      refine CategoryTheory.Limits.comp_zero.trans ?_
      have Rchain : _ := (Category.assoc (z' ≫ (((TauCeti.CategoryTheory.fromStrictMonoCechComplex (fun i => (Proj.map ψ hψ) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))).app ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj).f n)) (((TauCeti.CategoryTheory.cechComplexCompIso (Opens.map (Proj.map ψ hψ).base) ((fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))) ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj (fun _ _ ↦ inferInstance)).hom).f n) (Pi.π _ bnd)).trans
        ((Category.assoc z' (((TauCeti.CategoryTheory.fromStrictMonoCechComplex (fun i => (Proj.map ψ hψ) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))).app ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj).f n) ((((TauCeti.CategoryTheory.cechComplexCompIso (Opens.map (Proj.map ψ hψ).base) ((fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))) ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj (fun _ _ ↦ inferInstance)).hom).f n) ≫ Pi.π _ bnd)).trans
        ((congrArg (fun t => z' ≫ ((((TauCeti.CategoryTheory.fromStrictMonoCechComplex (fun i => (Proj.map ψ hψ) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))).app ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj).f n) ≫ t)) e2).trans
        ((congrArg (fun t => z' ≫ t) (Category.assoc (((TauCeti.CategoryTheory.fromStrictMonoCechComplex (fun i => (Proj.map ψ hψ) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))).app ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj).f n) (Pi.π _ bnd) (((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj.map (Pi.lift fun j ↦ (Opens.map (Proj.map ψ hψ).base).map (Pi.π (fun j ↦ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b (bnd j)))) j)).op)).symm).trans
        ((congrArg (fun t => z' ≫ (t ≫ (((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj.map (Pi.lift fun j ↦ (Opens.map (Proj.map ψ hψ).base).map (Pi.π (fun j ↦ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b (bnd j)))) j)).op))) eR).trans
        ((congrArg (fun t => z' ≫ t) CategoryTheory.Limits.zero_comp).trans CategoryTheory.Limits.comp_zero)))))
      exact Rchain.symm
  refine (Category.assoc z _ _).symm.trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun t => t ≫ ((TauCeti.CategoryTheory.cechComplexCompIso (Opens.map (Proj.map ψ hψ).base) ((fun i => Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))) ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj (fun _ _ ↦ inferInstance)).inv.f n)) hmain).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun t => (z' ≫ (((TauCeti.CategoryTheory.fromStrictMonoCechComplex (fun i => (Proj.map ψ hψ) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b i)))).app ((SheafOfModules.toSheaf (Proj (homogeneousSubmodule R' M')).ringCatSheaf).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))).obj).f n)) ≫ t) hSShom).trans ?_
  exact Category.comp_id _

end HodgeAtoms
