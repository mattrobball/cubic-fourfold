module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

namespace HodgeAtoms

set_option linter.style.haveILetI false in
/-- An injective field homomorphism induces an injective map on singular cohomology. -/
@[blueprint "def.singular_cohomology_coefficient_change.injective"]
theorem singularCoefficientChange_injective {K L : Type} [Field K] [Field L]
    (φ : K →+* L) (hφ : Function.Injective φ) (T : TopCat.{0}) (n : ℕ) :
    Function.Injective (((HodgeAtoms.singularCoefficientChange φ T).1.2 n).hom) := by
  let R := ModuleCat.restrictScalars.{0} φ
  let B := ModuleCat.of K (ULift.{0} K)
  let B' := ModuleCat.of L (ULift.{0} L)
  let D := T.singularCochainComplex B K B
  let D' := T.singularCochainComplex B' L B'
  have hcoh :
      (singularCoefficientChange φ T).1.2 n =
        HomologicalComplex.homologyMap (singularCoefficientChange φ T).1.1 n ≫
          ((D'.sc n).mapHomologyIso R).hom :=
    (singularCoefficientChange φ T).2.2 n
  letI : Algebra K L := φ.toAlgebra
  have hker : LinearMap.ker (Algebra.linearMap K L) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y hxy
    apply hφ
    simpa [Algebra.linearMap_apply, RingHom.algebraMap_toAlgebra] using hxy
  obtain ⟨ρ, hρ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K L) hker
  have hρ_apply (x : K) : ρ (φ x) = x := by
    simpa [LinearMap.comp_apply, LinearMap.id_apply, Algebra.linearMap_apply,
      RingHom.algebraMap_toAlgebra] using DFunLike.congr_fun hρ x
  let C := (TopCat.toSSet.obj T).chainComplex B
  let C' := (TopCat.toSSet.obj T).chainComplex B'
  let ι : ∀ {m : ℕ}, (TopCat.toSSet.obj T) _⦋m⦌ → (B ⟶ C.X m) :=
    fun σ => SSet.ιChainComplex (R := B) (TopCat.toSSet.obj T) σ
  let ι' : ∀ {m : ℕ}, (TopCat.toSSet.obj T) _⦋m⦌ → (B' ⟶ C'.X m) :=
    fun σ => SSet.ιChainComplex (R := B') (TopCat.toSSet.obj T) σ
  have extK : ∀ (m : ℕ) (h h' : C.X m ⟶ B),
      (∀ σ, (ι σ ≫ h).hom (ULift.up 1) = (ι σ ≫ h').hom (ULift.up 1)) → h = h' := by
    intro m h h' H
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx : x = x.down • (ULift.up 1 : ULift.{0} K) := by
      apply ULift.ext
      exact (mul_one x.down).symm
    rw [hx, map_smul, map_smul]
    exact congrArg _ (H σ)
  let ret0 : ∀ m : ℕ, (C'.X m ⟶ B') → (C.X m ⟶ B) := fun m g =>
    Sigma.desc (fun σ : (TopCat.toSSet.obj T) _⦋m⦌ =>
      ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ
        LinearMap.mulRight K (ρ ((ι' σ ≫ g).hom (ULift.up 1)).down) ∘ₗ
        ULift.moduleEquiv.toLinearMap))
  have ret0_val : ∀ (m : ℕ) (g : C'.X m ⟶ B') (σ : (TopCat.toSSet.obj T) _⦋m⦌),
      ((ι σ ≫ ret0 m g).hom (ULift.up 1)).down =
        ρ ((ι' σ ≫ g).hom (ULift.up 1)).down := by
    intro m g σ
    have h : ι σ ≫ ret0 m g =
        ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ
          LinearMap.mulRight K (ρ ((ι' σ ≫ g).hom (ULift.up 1)).down) ∘ₗ
          ULift.moduleEquiv.toLinearMap) := Sigma.ι_comp_desc _ _
    rw [h]
    exact one_mul _
  have ret0_add : ∀ (m : ℕ) (g g' : C'.X m ⟶ B'),
      ret0 m (g + g') = ret0 m g + ret0 m g' := by
    intro m g g'
    apply extK
    intro σ
    apply ULift.ext
    simp only [Preadditive.comp_add, ModuleCat.hom_add, LinearMap.add_apply, ret0_val]
    change ρ (((ι' σ ≫ g).hom (ULift.up 1)).down + ((ι' σ ≫ g').hom (ULift.up 1)).down) =
      ((ι σ ≫ ret0 m g).hom (ULift.up 1)).down +
        ((ι σ ≫ ret0 m g').hom (ULift.up 1)).down
    rw [ret0_val, ret0_val, map_add]
  have ret0_smul : ∀ (m : ℕ) (q : K) (g : C'.X m ⟶ B'),
      ret0 m (φ q • g) = q • ret0 m g := by
    intro m q g
    apply extK
    intro σ
    apply ULift.ext
    rw [ret0_val]
    simp only [Linear.comp_smul, ModuleCat.hom_smul, LinearMap.smul_apply]
    change ρ (φ q * ((ι' σ ≫ g).hom (ULift.up 1)).down) =
      q * ((ι σ ≫ ret0 m g).hom (ULift.up 1)).down
    rw [ret0_val]
    have hv :
        ρ (φ q * ((ι' σ ≫ g).hom (ULift.up 1)).down) =
          q * ρ (((ι' σ ≫ g).hom (ULift.up 1)).down) := by
      simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra, smul_eq_mul] using
        (ρ.map_smul q (((ι' σ ≫ g).hom (ULift.up 1)).down))
    exact hv
  have key : ∀ (i : ℕ) (g : C'.X i ⟶ B'),
      C.d (i + 1) i ≫ ret0 i g = ret0 (i + 1) (C'.d (i + 1) i ≫ g) := by
    intro i g
    apply extK
    intro σ
    have d : ι σ ≫ C.d (i + 1) i =
        ∑ j : Fin (i + 2), ((-1 : ℤ) ^ j.val) • ι ((TopCat.toSSet.obj T).δ j σ) :=
      SSet.ιChainComplex_d (TopCat.toSSet.obj T) B σ
    have d' : ι' σ ≫ C'.d (i + 1) i =
        ∑ j : Fin (i + 2), ((-1 : ℤ) ^ j.val) • ι' ((TopCat.toSSet.obj T).δ j σ) :=
      SSet.ιChainComplex_d (TopCat.toSSet.obj T) B' σ
    apply ULift.ext
    rw [← Category.assoc, ret0_val, ← Category.assoc, d, d',
      Preadditive.sum_comp, Preadditive.sum_comp]
    simp only [Preadditive.zsmul_comp, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
      LinearMap.sum_apply, LinearMap.smul_apply]
    symm
    change ρ (ULift.moduleEquiv (R := L) (∑ x : Fin (i + 2),
        (-1 : ℤ) ^ x.val • (ι' ((TopCat.toSSet.obj T).δ x σ) ≫ g).hom (ULift.up 1))) =
      ULift.moduleEquiv (R := K) (∑ x : Fin (i + 2),
        (-1 : ℤ) ^ x.val • (ι ((TopCat.toSSet.obj T).δ x σ) ≫ ret0 i g).hom (ULift.up 1))
    simp only [map_sum, map_zsmul, ULift.moduleEquiv_apply, ret0_val]
  let s : (R.mapHomologicalComplex (ComplexShape.up ℕ)).obj D' ⟶ D :=
    { f := fun m =>
        letI : Module K (D'.X m) := Module.compHom _ φ
        let Lm : D'.X m →ₗ[K] (C.X m ⟶ B) :=
          { toFun := ret0 m
            map_add' := ret0_add m
            map_smul' := fun q g => by
              rw [show q • g = φ q • g by with_unfolding_all rfl]
              exact ret0_smul m q g }
        ModuleCat.ofHom Lm
      comm' := by
        intro i j hij
        have hij' : i + 1 = j := hij
        subst hij'
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro g
        change C.d (i + 1) i ≫ ret0 i g = ret0 (i + 1) (C'.d (i + 1) i ≫ g)
        exact key i g }
  have left_inv : ∀ (m : ℕ) (f : C.X m ⟶ B),
      ret0 m (((singularCoefficientChange φ T).1.1.f m).hom f) = f := by
    intro m f
    apply extK
    intro σ
    apply ULift.ext
    have hv := ret0_val m (((singularCoefficientChange φ T).1.1.f m).hom f) σ
    rw [hv]
    have h1 := (singularCoefficientChange φ T).2.1 m f σ
    rw [h1]
    exact hρ_apply _
  have hs : (singularCoefficientChange φ T).1.1 ≫ s = 𝟙 D := by
    apply HomologicalComplex.hom_ext
    intro m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    have hret : (s.f m).hom (((singularCoefficientChange φ T).1.1.f m).hom f) =
        ret0 m (((singularCoefficientChange φ T).1.1.f m).hom f) := by
      with_unfolding_all rfl
    rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply, hret]
    exact left_inv m f
  rw [hcoh, ModuleCat.hom_comp, LinearMap.coe_comp]
  refine Function.Injective.comp ?_ ?_
  · intro x y hxy
    have hleft : ∀ z,
        (((D'.sc n).mapHomologyIso R).inv).hom
          ((((D'.sc n).mapHomologyIso R).hom).hom z) = z := by
      intro z
      simp
    exact (hleft x).symm.trans ((congr_arg _ hxy).trans (hleft y))
  · intro x y hxy
    have hhm :
        HomologicalComplex.homologyMap (singularCoefficientChange φ T).1.1 n ≫
            HomologicalComplex.homologyMap s n = 𝟙 _ := by
      rw [← HomologicalComplex.homologyMap_comp, hs, HomologicalComplex.homologyMap_id]
    have hleft : ∀ z,
        (HomologicalComplex.homologyMap s n).hom
          ((HomologicalComplex.homologyMap (singularCoefficientChange φ T).1.1 n).hom z) = z := by
      intro z
      simpa [ModuleCat.comp_apply, ModuleCat.id_apply] using
        congr_arg (fun f : _ ⟶ _ => (f : _ → _) z) hhm
    exact (hleft x).symm.trans ((congr_arg _ hxy).trans (hleft y))

end HodgeAtoms
