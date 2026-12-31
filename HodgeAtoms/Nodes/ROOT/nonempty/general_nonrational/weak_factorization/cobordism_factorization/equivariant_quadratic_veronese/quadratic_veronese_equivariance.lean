module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_over_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.sym2_linearization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.projective_bundle_action_commutation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action_general.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.projective_bundle_action_commutation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.veronese_graded_algebra
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Basic
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.CategoryTheory.GradedObject.Veronese
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_algebra_hom.api
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.relative_proj_veronese_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.relative_proj_veronese_chart.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.veronese_section_maps.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_base_change
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map
import StacksFrontier.AlgebraicGeometry.Constructions.ProjDegreeScaling
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveBundleMap_relativeProjMap_transport
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.canonical_comparison_fst
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

/-- Equivariance from a comparison square: if the lifted actions factor
through the comparison isomorphisms `cE`, `cF`, and `g` between the
pulled-back bundles intertwines the pullback of `f`
along `q` and the projective-bundle maps induced by the linearizations, then
`f` commutes with the lifted actions. -/
theorem projectiveBundleActionCommutation_of_comparison_square
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)]
    (E F : X.Modules) [instE : E.IsQuasicoherent] [instF : F.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G) p E)
    (M : CoherentLinearizationGeneral (G := G) p F)
    (f : E.projectiveBundle ⟶ F.projectiveBundle)
    (h : f ≫ F.projectiveBundleπ = E.projectiveBundleπ)
    (hqE : (((Scheme.Modules.pullback
      ((Over.forget S).map (snd G (Over.mk p)))).obj E)).IsQuasicoherent)
    (hqF : (((Scheme.Modules.pullback
      ((Over.forget S).map (snd G (Over.mk p)))).obj F)).IsQuasicoherent)
    (cE : @AlgebraicGeometry.Scheme.Modules.projectiveBundle _
        ((Scheme.Modules.pullback
          ((Over.forget S).map (snd G (Over.mk p)))).obj E) hqE ≅
      pullback E.projectiveBundleπ ((Over.forget S).map (snd G (Over.mk p))))
    (cF : @AlgebraicGeometry.Scheme.Modules.projectiveBundle _
        ((Scheme.Modules.pullback
          ((Over.forget S).map (snd G (Over.mk p)))).obj F) hqF ≅
      pullback F.projectiveBundleπ ((Over.forget S).map (snd G (Over.mk p))))
    (hE : inducedProjectiveBundleActionGeneral p E L =
      cE.inv ≫ @AlgebraicGeometry.Scheme.Modules.projectiveBundleMap X
        ((Over.forget S).obj (G ⊗ Over.mk p))
        ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))) E
        ((Scheme.Modules.pullback
          ((Over.forget S).map (snd G (Over.mk p)))).obj E)
        instE hqE L.pullbackIso.hom inferInstance)
    (hF : inducedProjectiveBundleActionGeneral p F M =
      cF.inv ≫ @AlgebraicGeometry.Scheme.Modules.projectiveBundleMap X
        ((Over.forget S).obj (G ⊗ Over.mk p))
        ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))) F
        ((Scheme.Modules.pullback
          ((Over.forget S).map (snd G (Over.mk p)))).obj F)
        instF hqF M.pullbackIso.hom inferInstance)
    (g : @AlgebraicGeometry.Scheme.Modules.projectiveBundle _
        ((Scheme.Modules.pullback
          ((Over.forget S).map (snd G (Over.mk p)))).obj E) hqE ⟶
      @AlgebraicGeometry.Scheme.Modules.projectiveBundle _
        ((Scheme.Modules.pullback
          ((Over.forget S).map (snd G (Over.mk p)))).obj F) hqF)
    (hgq : g ≫ cF.hom =
      cE.hom ≫ pullback.map E.projectiveBundleπ
        ((Over.forget S).map (snd G (Over.mk p)))
        F.projectiveBundleπ ((Over.forget S).map (snd G (Over.mk p)))
        f (𝟙 _) (𝟙 _) (by simpa using h.symm) (by simp))
    (hgL : @AlgebraicGeometry.Scheme.Modules.projectiveBundleMap X
        ((Over.forget S).obj (G ⊗ Over.mk p))
        ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))) E
        ((Scheme.Modules.pullback
          ((Over.forget S).map (snd G (Over.mk p)))).obj E)
        instE hqE L.pullbackIso.hom inferInstance ≫ f =
      g ≫ @AlgebraicGeometry.Scheme.Modules.projectiveBundleMap X
        ((Over.forget S).obj (G ⊗ Over.mk p))
        ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))) F
        ((Scheme.Modules.pullback
          ((Over.forget S).map (snd G (Over.mk p)))).obj F)
        instF hqF M.pullbackIso.hom inferInstance) :
    ProjectiveBundleActionCommutation p E F L M f h := by
  rw [ProjectiveBundleActionCommutation_iff]
  have key : cE.inv ≫ g =
      pullback.map E.projectiveBundleπ ((Over.forget S).map (snd G (Over.mk p)))
        F.projectiveBundleπ ((Over.forget S).map (snd G (Over.mk p)))
        f (𝟙 _) (𝟙 _) (by simpa using h.symm) (by simp) ≫ cF.inv := by
    calc cE.inv ≫ g = cE.inv ≫ g ≫ cF.hom ≫ cF.inv := by
          simp
      _ = cE.inv ≫ cE.hom ≫ pullback.map E.projectiveBundleπ
            ((Over.forget S).map (snd G (Over.mk p)))
            F.projectiveBundleπ ((Over.forget S).map (snd G (Over.mk p)))
            f (𝟙 _) (𝟙 _) (by simpa using h.symm) (by simp) ≫ cF.inv := by
          rw [← Category.assoc g cF.hom cF.inv, hgq]; simp only [Category.assoc]
      _ = pullback.map E.projectiveBundleπ
            ((Over.forget S).map (snd G (Over.mk p)))
            F.projectiveBundleπ ((Over.forget S).map (snd G (Over.mk p)))
            f (𝟙 _) (𝟙 _) (by simpa using h.symm) (by simp) ≫ cF.inv := by
          simp
  calc inducedProjectiveBundleActionGeneral p E L ≫ f
      = cE.inv ≫ g ≫ @AlgebraicGeometry.Scheme.Modules.projectiveBundleMap X
          ((Over.forget S).obj (G ⊗ Over.mk p))
          ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))) F
          ((Scheme.Modules.pullback
            ((Over.forget S).map (snd G (Over.mk p)))).obj F)
          instF hqF M.pullbackIso.hom inferInstance := by
        rw [hE]; simp only [Category.assoc]; rw [hgL]
    _ = pullback.map E.projectiveBundleπ ((Over.forget S).map (snd G (Over.mk p)))
          F.projectiveBundleπ ((Over.forget S).map (snd G (Over.mk p)))
          f (𝟙 _) (𝟙 _) (by simpa using h.symm) (by simp) ≫ cF.inv ≫
        @AlgebraicGeometry.Scheme.Modules.projectiveBundleMap X
          ((Over.forget S).obj (G ⊗ Over.mk p))
          ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))) F
          ((Scheme.Modules.pullback
            ((Over.forget S).map (snd G (Over.mk p)))).obj F)
          instF hqF M.pullbackIso.hom inferInstance := by
        rw [← Category.assoc, key, Category.assoc]
    _ = pullback.map E.projectiveBundleπ ((Over.forget S).map (snd G (Over.mk p)))
          F.projectiveBundleπ ((Over.forget S).map (snd G (Over.mk p)))
          f (𝟙 _) (𝟙 _) (by simpa using h.symm) (by simp) ≫
        inducedProjectiveBundleActionGeneral p F M := by
        rw [hF]

/-- A morphism of graded monoid objects commutes with the reindexed
(Veronese) multiplications: tensoring its components in degrees `d * i` and
`d * j` and then multiplying in the `d`-th Veronese subalgebra of the target
is multiplying in the `d`-th Veronese subalgebra of the source and then
applying the component in degree `d * (i + j)`. -/
theorem veroneseMul_map_mul {C : Type*} [Category* C] [MonoidalCategory C]
    [∀ (X₁ X₂ : GradedObject ℕ C), GradedObject.HasTensor X₁ X₂]
    [∀ (X₁ X₂ X₃ : GradedObject ℕ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
    [∀ (X₁ X₂ X₃ : GradedObject ℕ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
    [HasInitial C]
    [∀ X₁, PreservesColimit (Functor.empty C) ((curriedTensor C).obj X₁)]
    [∀ X₂, PreservesColimit (Functor.empty C) ((curriedTensor C).flip.obj X₂)]
    [∀ (X₁ X₂ X₃ X₄ : GradedObject ℕ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
    {A B : Mon (GradedObject ℕ C)} (f : A ⟶ B) (d i j : ℕ) :
    (f.hom (d * i) ⊗ₘ f.hom (d * j)) ≫ B.veroneseMul d i j =
      A.veroneseMul d i j ≫ f.hom (d * (i + j)) := by
  have hmulA : A.veroneseMul d i j =
      A.mul (d * i) (d * j) ≫
        eqToHom (congrArg A.X (Nat.mul_add d i j).symm) :=
    Mon.veroneseMul_eq A d i j
  have hmulB : B.veroneseMul d i j =
      B.mul (d * i) (d * j) ≫
        eqToHom (congrArg B.X (Nat.mul_add d i j).symm) :=
    Mon.veroneseMul_eq B d i j
  have hnat {n m : ℕ} (h : n = m) :
      f.hom n ≫ eqToHom (congrArg B.X h) =
        eqToHom (congrArg A.X h) ≫ f.hom m := by
    subst h
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [hmulA, hmulB, ← Category.assoc, Mon.map_mul, Category.assoc,
    hnat (Nat.mul_add d i j).symm, Category.assoc]

/-- Multiplication squares compose along arrows and component isomorphisms:
the squares for `α`, for `φ` and for `β` imply the square for
`α ≫ φ ≫ β.symm`, by cancelling `β₃` on the right. -/
theorem tensorMulSquare_comp {C : Type*} [Category* C] [MonoidalCategory C]
    {S₁ S₂ S₃ M₁ M₂ M₃ N₁ N₂ N₃ T₁ T₂ T₃ : C}
    (mS : S₁ ⊗ S₂ ⟶ S₃) (mM : M₁ ⊗ M₂ ⟶ M₃) (mN : N₁ ⊗ N₂ ⟶ N₃)
    (mT : T₁ ⊗ T₂ ⟶ T₃)
    (α₁ : S₁ ⟶ M₁) (α₂ : S₂ ⟶ M₂) (α₃ : S₃ ⟶ M₃)
    (φ₁ : M₁ ⟶ N₁) (φ₂ : M₂ ⟶ N₂) (φ₃ : M₃ ⟶ N₃)
    (β₁ : T₁ ≅ N₁) (β₂ : T₂ ≅ N₂) (β₃ : T₃ ≅ N₃)
    (hα : (α₁ ⊗ₘ α₂) ≫ mM = mS ≫ α₃)
    (hφ : (φ₁ ⊗ₘ φ₂) ≫ mN = mM ≫ φ₃)
    (hβ : (β₁.hom ⊗ₘ β₂.hom) ≫ mN = mT ≫ β₃.hom) :
    ((α₁ ≫ φ₁ ≫ β₁.inv) ⊗ₘ (α₂ ≫ φ₂ ≫ β₂.inv)) ≫ mT =
      mS ≫ (α₃ ≫ φ₃ ≫ β₃.inv) := by
  apply (cancel_mono β₃.hom).mp
  have htens : (((α₁ ≫ φ₁ ≫ β₁.inv) ⊗ₘ (α₂ ≫ φ₂ ≫ β₂.inv)) ≫ mT) ≫ β₃.hom
      = ((α₁ ⊗ₘ α₂) ≫ (φ₁ ⊗ₘ φ₂)) ≫ ((β₁.inv ⊗ₘ β₂.inv) ≫ (mT ≫ β₃.hom)) := by
    rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom]
    simp only [Category.assoc]
  calc (((α₁ ≫ φ₁ ≫ β₁.inv) ⊗ₘ (α₂ ≫ φ₂ ≫ β₂.inv)) ≫ mT) ≫ β₃.hom
      = ((α₁ ⊗ₘ α₂) ≫ (φ₁ ⊗ₘ φ₂)) ≫ ((β₁.inv ⊗ₘ β₂.inv) ≫ (mT ≫ β₃.hom)) :=
        htens
    _ = ((α₁ ⊗ₘ α₂) ≫ (φ₁ ⊗ₘ φ₂)) ≫ mN := by
        rw [← hβ, ← Category.assoc (β₁.inv ⊗ₘ β₂.inv) (β₁.hom ⊗ₘ β₂.hom) mN,
          tensorHom_comp_tensorHom β₁.inv β₂.inv β₁.hom β₂.hom,
          Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id, Category.id_comp]
    _ = (α₁ ⊗ₘ α₂) ≫ (mM ≫ φ₃) := by
        rw [Category.assoc (α₁ ⊗ₘ α₂) (φ₁ ⊗ₘ φ₂) mN, hφ]
    _ = mS ≫ (α₃ ≫ φ₃) := by
        rw [← Category.assoc (α₁ ⊗ₘ α₂) mM φ₃, hα, Category.assoc]
    _ = (mS ≫ (α₃ ≫ φ₃ ≫ β₃.inv)) ≫ β₃.hom := by
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The map between the even-degree Veronese graded algebras of `D` and `D'`
induced by an isomorphism `e : D ≅ D'`: in degree `n` its component is the
degree-`2n` component of the graded symmetric algebra map induced by `e`,
transported onto the Veronese components along the canonical identifications
`(Sym D)^{(2)}_n = (Sym D)_{2n}` and `(Sym D')_{2n} = (Sym D')^{(2)}_n` (with the
components of `Sym D` and `Sym D'` identified with those of their underlying
monoid objects). -/
noncomputable def quadraticVeroneseAlgebraMapOfIso {T : Scheme}
    {D D' : TauCeti.AlgebraicGeometry.QuasicoherentSheaf T} (e : D ≅ D') :
    veroneseGradedAlgebra ((gradedSymmetricAlgebra T).obj D) 2 ⟶
      veroneseGradedAlgebra ((gradedSymmetricAlgebra T).obj D') 2 :=
  let ψ : (gradedSymmetricAlgebra T).obj D ⟶ (gradedSymmetricAlgebra T).obj D' :=
    (gradedSymmetricAlgebra T).map (ObjectProperty.homMk e.hom.hom)
  let A := (gradedSymmetricAlgebra T).obj D
  let B := (gradedSymmetricAlgebra T).obj D'
  let V := veroneseGradedAlgebra A 2
  let V' := veroneseGradedAlgebra B 2
  let hX : ∀ n, V.obj.X n = A.obj.X (2 * n) := fun n ↦ CommMon.veronese_X A.obj 2 n
  let hX' : ∀ n, V'.obj.X n = B.obj.X (2 * n) := fun n ↦ CommMon.veronese_X B.obj 2 n
  GradedQuasicoherentAlgebra.homMk
      (fun n ↦ eqToHom (hX n) ≫ ψ.hom.hom.hom (2 * n) ≫ eqToHom (hX' n).symm)
      (by
        have honeV : V.obj.toMon.one ≫ eqToHom (hX 0) = A.obj.toMon.veroneseOne 2 :=
          CommMon.veronese_one_comp_eqToHom A.obj 2
        have honeV' : V'.obj.toMon.one ≫ eqToHom (hX' 0) = B.obj.toMon.veroneseOne 2 :=
          CommMon.veronese_one_comp_eqToHom B.obj 2
        have honeA : A.obj.toMon.veroneseOne 2 =
            A.obj.toMon.one ≫ eqToHom (congrArg A.obj.toMon.X (Nat.mul_zero 2).symm) :=
          Mon.veroneseOne_eq A.obj.toMon 2
        have honeB : B.obj.toMon.veroneseOne 2 =
            B.obj.toMon.one ≫ eqToHom (congrArg B.obj.toMon.X (Nat.mul_zero 2).symm) :=
          Mon.veroneseOne_eq B.obj.toMon 2
        have hmid :
            eqToHom (congrArg A.obj.toMon.X (Nat.mul_zero 2).symm) ≫
              ψ.hom.hom.hom (2 * 0) =
            ψ.hom.hom.hom 0 ≫
              eqToHom (congrArg B.obj.toMon.X (Nat.mul_zero 2).symm) := by
          have hdA : congrArg A.obj.toMon.X (Nat.mul_zero 2).symm = rfl := Subsingleton.elim _ _
          have hdB : congrArg B.obj.toMon.X (Nat.mul_zero 2).symm = rfl := Subsingleton.elim _ _
          rw [hdA, hdB]
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        have hcancel : eqToHom (hX' 0) ≫ eqToHom (hX' 0).symm = 𝟙 _ :=
          (eqToHom_trans (hX' 0) (hX' 0).symm).trans
            (eqToHom_refl (V'.obj.X 0) ((hX' 0).trans (hX' 0).symm))
        have honeV'inv : V'.obj.toMon.one =
            B.obj.toMon.veroneseOne 2 ≫ eqToHom (hX' 0).symm :=
          (Category.comp_id V'.obj.toMon.one).symm.trans <|
            (congrArg (fun f => V'.obj.toMon.one ≫ f) hcancel.symm).trans <|
              (Category.assoc V'.obj.toMon.one (eqToHom (hX' 0))
                (eqToHom (hX' 0).symm)).symm.trans <|
                congrArg (fun f => f ≫ eqToHom (hX' 0).symm) honeV'
        have h1 : V.obj.toMon.one ≫
              (eqToHom (hX 0) ≫ ψ.hom.hom.hom (2 * 0) ≫ eqToHom (hX' 0).symm) =
            (V.obj.toMon.one ≫ eqToHom (hX 0)) ≫
              (ψ.hom.hom.hom (2 * 0) ≫ eqToHom (hX' 0).symm) :=
          (Category.assoc _ _ _).symm
        have h2 : (V.obj.toMon.one ≫ eqToHom (hX 0)) ≫
              (ψ.hom.hom.hom (2 * 0) ≫ eqToHom (hX' 0).symm) =
            A.obj.toMon.veroneseOne 2 ≫ (ψ.hom.hom.hom (2 * 0) ≫ eqToHom (hX' 0).symm) :=
          congrArg (fun f => f ≫ (ψ.hom.hom.hom (2 * 0) ≫ eqToHom (hX' 0).symm)) honeV
        have h3 : A.obj.toMon.veroneseOne 2 ≫ (ψ.hom.hom.hom (2 * 0) ≫ eqToHom (hX' 0).symm) =
            (A.obj.toMon.one ≫ eqToHom (congrArg A.obj.toMon.X (Nat.mul_zero 2).symm)) ≫
              (ψ.hom.hom.hom (2 * 0) ≫ eqToHom (hX' 0).symm) :=
          congrArg (fun f => f ≫ (ψ.hom.hom.hom (2 * 0) ≫ eqToHom (hX' 0).symm)) honeA
        have h4 : (A.obj.toMon.one ≫ eqToHom (congrArg A.obj.toMon.X (Nat.mul_zero 2).symm)) ≫
              (ψ.hom.hom.hom (2 * 0) ≫ eqToHom (hX' 0).symm) =
            A.obj.toMon.one ≫
              ((ψ.hom.hom.hom 0 ≫ eqToHom (congrArg B.obj.toMon.X (Nat.mul_zero 2).symm)) ≫
                eqToHom (hX' 0).symm) :=
          (Category.assoc _ _ _).trans <|
            (congrArg (fun g => A.obj.toMon.one ≫ g)
              ((Category.assoc _ _ _).symm.trans
                (congrArg (· ≫ eqToHom (hX' 0).symm) hmid)))
        have h5 : A.obj.toMon.one ≫
              ((ψ.hom.hom.hom 0 ≫ eqToHom (congrArg B.obj.toMon.X (Nat.mul_zero 2).symm)) ≫
                eqToHom (hX' 0).symm) =
            (B.obj.toMon.one ≫ eqToHom (congrArg B.obj.toMon.X (Nat.mul_zero 2).symm)) ≫
              eqToHom (hX' 0).symm :=
          (Category.assoc _ _ _).symm.trans <|
            congrArg (fun g => g ≫ eqToHom (hX' 0).symm)
              ((Category.assoc _ _ _).symm.trans
                (congrArg (· ≫ eqToHom (congrArg B.obj.toMon.X (Nat.mul_zero 2).symm))
                  (Mon.one_map ψ.hom.hom)))
        have h6 : (B.obj.toMon.one ≫ eqToHom (congrArg B.obj.toMon.X (Nat.mul_zero 2).symm)) ≫
              eqToHom (hX' 0).symm =
            B.obj.toMon.veroneseOne 2 ≫ eqToHom (hX' 0).symm :=
          congrArg (fun f => f ≫ eqToHom (hX' 0).symm) honeB.symm
        exact h1.trans <| h2.trans <| h3.trans <| h4.trans <| h5.trans <| h6.trans honeV'inv.symm)
      (by
        intro i j
        have hmulV : V.obj.toMon.mul i j ≫ eqToHom (hX (i + j)) =
            (eqToHom (hX i) ⊗ₘ eqToHom (hX j)) ≫ A.obj.toMon.veroneseMul 2 i j :=
          CommMon.veronese_mul_comp_eqToHom A.obj 2 i j
        have hmulV' : V'.obj.toMon.mul i j ≫ eqToHom (hX' (i + j)) =
            (eqToHom (hX' i) ⊗ₘ eqToHom (hX' j)) ≫ B.obj.toMon.veroneseMul 2 i j :=
          CommMon.veronese_mul_comp_eqToHom B.obj 2 i j
        let α (n : ℕ) := eqToHom (hX n)
        let β (n : ℕ) := eqToHom (hX' n).symm
        have hmain := tensorMulSquare_comp (V.obj.toMon.mul i j)
          (A.obj.toMon.veroneseMul 2 i j) (B.obj.toMon.veroneseMul 2 i j)
          (V'.obj.toMon.mul i j)
          (α i) (α j) (α (i + j))
          (ψ.hom.hom.hom (2 * i)) (ψ.hom.hom.hom (2 * j)) (ψ.hom.hom.hom (2 * (i + j)))
          (eqToIso (hX' i)) (eqToIso (hX' j)) (eqToIso (hX' (i + j)))
          hmulV.symm (veroneseMul_map_mul ψ.hom.hom 2 i j) hmulV'.symm
        exact hmain)

/-- Components of the induced map on even degrees. -/
private theorem quadraticVeroneseAlgebraMapOfIso_component {T : Scheme}
    {D D' : QuasicoherentSheaf T} (e : D ≅ D') (n : ℕ) :
    (quadraticVeroneseAlgebraMapOfIso e).hom.hom.hom n =
      eqToHom (CommMon.veronese_X ((gradedSymmetricAlgebra T).obj D).obj 2 n) ≫
        ((gradedSymmetricAlgebra T).map e.hom).hom.hom.hom (2 * n) ≫
        eqToHom (CommMon.veronese_X ((gradedSymmetricAlgebra T).obj D').obj 2 n).symm := by
  unfold quadraticVeroneseAlgebraMapOfIso
  dsimp only
  erw [GradedQuasicoherentAlgebra.homMk_hom_hom_hom]
  rfl

/-- Naturality of the map out of the symmetric algebra on the second symmetric
power, checked on its generators. -/
private theorem quadraticVeroneseAlgebraHom_naturality {T : Scheme}
    {D D' : QuasicoherentSheaf T} (e : D ≅ D') :
    let D₂ : QuasicoherentSheaf T :=
      ⟨(SheafOfModules.symmetricPower T.sheaf 2).obj D.obj, inferInstance⟩
    let D₂' : QuasicoherentSheaf T :=
      ⟨(SheafOfModules.symmetricPower T.sheaf 2).obj D'.obj, inferInstance⟩
    let u : D₂ ⟶ D₂' :=
      ObjectProperty.homMk ((SheafOfModules.symmetricPower T.sheaf 2).map e.hom.hom)
    quadraticVeroneseAlgebraHom D ≫ quadraticVeroneseAlgebraMapOfIso e =
      (gradedSymmetricAlgebra T).map u ≫ quadraticVeroneseAlgebraHom D' := by
  intro D₂ D₂' u
  obtain ⟨h, hd, -⟩ := quadraticVeroneseAlgebraHom_eq_lift_eqToHom D
  obtain ⟨h', hd', -⟩ := quadraticVeroneseAlgebraHom_eq_lift_eqToHom D'
  rw [hd, hd', gradedSymmetricAlgebraLift_comp, gradedSymmetricAlgebra_map_comp_lift]
  apply congrArg gradedSymmetricAlgebraLift
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom, u,
    GradedQuasicoherentAlgebra.degreeOne, GradedQuasicoherentAlgebra.degree_map_hom,
    quadraticVeroneseAlgebraMapOfIso_component, gradedSymmetricAlgebra_map_hom_hom_hom]
  have cancel {M N P Q R S U V : T.Modules} (a : M = P) (b : P = Q)
      (c : Q = R) (d : R = M) (φ : M ⟶ N) (i : N = S) (j : S = U)
      (k : U = V) (l : N = V) :
      eqToHom a ≫ eqToHom b ≫
          (eqToHom c ≫ (eqToHom d ≫ φ ≫ eqToHom i) ≫ eqToHom j) ≫ eqToHom k =
        φ ≫ eqToHom l := by
    subst P Q R S U V
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact cancel h _ _ _ ((SheafOfModules.symmetricPower T.sheaf 2).map e.hom.hom) _ _ _ h'

/-- Changing the module by an isomorphism acts on the even-degree sections
through the Veronese map of the graded symmetric algebra morphism. -/
private theorem quadraticVeroneseSections_naturality {T : Scheme}
    {D D' : QuasicoherentSheaf T} (e : D ≅ D') (U : T.Opens) :
    let A := (gradedSymmetricAlgebra T).obj D
    let B := (gradedSymmetricAlgebra T).obj D'
    let p := CommMon.gradedSectionsGradedHom ((gradedSymmetricAlgebra T).map e.hom).hom U
    let w := CommMon.gradedSectionsGradedHom (quadraticVeroneseAlgebraMapOfIso e).hom U
    w.comp ((veroneseSectionMaps A 2).2 U) =
      ((veroneseSectionMaps B 2).2 U).comp (TauCeti.GradedAlgebra.veroneseMap 2 p) := by
  intro A B p w
  let ψ := ((gradedSymmetricAlgebra T).map e.hom).hom
  let v := (quadraticVeroneseAlgebraMapOfIso e).hom
  let R := TauCeti.GradedAlgebra.veroneseGrading (A.obj.gradedSectionsGrading U) 2
  let R' := TauCeti.GradedAlgebra.veroneseGrading (B.obj.gradedSectionsGrading U) 2
  have key (k : ℕ) (s : Γ(A.obj.X (2 * k), U)) :
      (v.hom.hom k).app U ((eqToHom (CommMon.veronese_X A.obj 2 k).symm).app U s) =
        (eqToHom (CommMon.veronese_X B.obj 2 k).symm).app U
          ((ψ.hom.hom (2 * k)).app U s) := by
    have h : eqToHom (CommMon.veronese_X A.obj 2 k).symm ≫ v.hom.hom k =
        ψ.hom.hom (2 * k) ≫ eqToHom (CommMon.veronese_X B.obj 2 k).symm := by
      dsimp only [v]
      erw [quadraticVeroneseAlgebraMapOfIso_component, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
    exact congrArg (fun a => a.app U s) h
  refine Stacks.GradedRing.gradedRingHom_ext R fun k a ha => ?_
  let z : R k := ⟨a, ha⟩
  rw [GradedRingHom.comp_apply, GradedRingHom.comp_apply]
  let z' : R' k := ⟨TauCeti.GradedAlgebra.veroneseMap 2 p z.1,
    (TauCeti.GradedAlgebra.veroneseMap 2 p).map_mem z.2⟩
  have hcomp : z'.1.1 (2 * k) = (ψ.hom.hom (2 * k)).app U (z.1.1 (2 * k)) := by
    have hcoe : z'.1.1 = CommMon.gradedSectionsMap ψ U z.1.1 :=
      (TauCeti.GradedAlgebra.coe_veroneseMap_apply 2 p z.1).trans
        (CommMon.gradedSectionsGradedHom_apply ψ U z.1.1)
    rw [hcoe, CommMon.gradedSectionsMap_apply]
  show (CommMon.gradedSectionsGradedHom v U)
      (((veroneseSectionMaps A 2).2 U).toRingHom.toFun z.1) =
    ((veroneseSectionMaps B 2).2 U).toRingHom.toFun z'.1
  rw [veroneseSectionMaps_snd_of A 2 U k z, veroneseSectionMaps_snd_of B 2 U k z',
    hcomp, CommMon.gradedSectionsGradedHom_apply]
  erw [CommMon.gradedSectionsMap_of]
  exact congrArg (DirectSum.of _ k) (key k _)

/-- On an affine chart the Veronese comparison intertwines the maps of relative Proj induced by
an isomorphism of modules. -/
private theorem quadraticVeroneseChart_naturality {T : Scheme}
    {D D' : QuasicoherentSheaf T} (e : D ≅ D')
    (hw : IsIso (quadraticVeroneseAlgebraMapOfIso e).hom) (U : T.AffineZariskiSite) :
    let A := (gradedSymmetricAlgebra T).obj D
    let B := (gradedSymmetricAlgebra T).obj D'
    let ψ := ((gradedSymmetricAlgebra T).map e.hom).hom
    let w := (quadraticVeroneseAlgebraMapOfIso e).hom
    Proj.map (CommMon.gradedSectionsGradedHom w U.toOpens)
        (CommMon.irrelevant_le_map_of_isIso w U.toOpens) ≫
        (relativeProjVeroneseChartIso A 2 U).hom =
      (relativeProjVeroneseChartIso B 2 U).hom ≫
        Proj.map (CommMon.gradedSectionsGradedHom ψ U.toOpens)
          (CommMon.irrelevant_le_map_of_isIso ψ U.toOpens) := by
  intro A B ψ w
  have hnat := Proj.map_veroneseMap_comp_veroneseIso_hom 2
    (CommMon.gradedSectionsGradedHom ψ U.toOpens)
    (CommMon.irrelevant_le_map_of_isIso ψ U.toOpens)
  erw [relativeProjVeroneseChartIso_hom A 2 U, relativeProjVeroneseChartIso_hom B 2 U,
    Proj.mapIso_hom, Proj.mapIso_hom]
  refine Eq.symm ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) hnat.symm).trans ?_
  refine ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _)
  exact (Proj.map_comp _ _ _ _).symm.trans
    ((AlgebraicGeometry.Proj.map_congr
      (quadraticVeroneseSections_naturality e U.toOpens).symm _ _).trans
      (Proj.map_comp _ _ _ _))

/-- The Veronese comparison intertwines the maps of relative Proj induced by
an isomorphism of modules. -/
private theorem quadraticVeroneseIso_naturality {T : Scheme}
    {D D' : QuasicoherentSheaf T} (e : D ≅ D')
    (hw : IsIso (quadraticVeroneseAlgebraMapOfIso e).hom) :
    let A := (gradedSymmetricAlgebra T).obj D
    let B := (gradedSymmetricAlgebra T).obj D'
    let ψ := ((gradedSymmetricAlgebra T).map e.hom).hom
    let w := (quadraticVeroneseAlgebraMapOfIso e).hom
    CommMon.relativeProjMap w (fun U _ => CommMon.irrelevant_le_map_of_isIso w U) ≫
        ((Over.forget T).mapIso (relativeProjVeroneseIso A 2)).hom =
      ((Over.forget T).mapIso (relativeProjVeroneseIso B 2)).hom ≫
        CommMon.relativeProjMap ψ (fun U _ => CommMon.irrelevant_le_map_of_isIso ψ U) := by
  intro A B ψ w
  refine (veroneseGradedAlgebra B 2).obj.relativeProjCover.hom_ext _ _
    fun (U : T.AffineZariskiSite) => ?_
  have glue {P Q R S P' Q' R' S' : Scheme}
      (i : P' ⟶ P) (j : Q' ⟶ Q) (k : R' ⟶ R) (l : S' ⟶ S)
      (a : P ⟶ Q) (b : P ⟶ R) (c : Q ⟶ S) (d : R ⟶ S)
      (a' : P' ⟶ Q') (b' : P' ⟶ R') (c' : Q' ⟶ S') (d' : R' ⟶ S')
      (ha : i ≫ a = a' ≫ j) (hb : i ≫ b = b' ≫ k)
      (hc : j ≫ c = c' ≫ l) (hd : k ≫ d = d' ≫ l) (h : a' ≫ c' = b' ≫ d') :
      i ≫ a ≫ c = i ≫ b ≫ d := by
    rw [← Category.assoc, ha, Category.assoc, hc, ← Category.assoc i, hb,
      Category.assoc, hd, ← Category.assoc, h, Category.assoc]
  exact glue ((veroneseGradedAlgebra B 2).obj.relativeProjCover.f U)
    ((veroneseGradedAlgebra A 2).obj.relativeProjCover.f U)
    (B.obj.relativeProjCover.f U) (A.obj.relativeProjCover.f U)
    _ _ _ _ _ _ _ _
    (CommMon.ι_relativeProjMap w (fun W _ => CommMon.irrelevant_le_map_of_isIso w W) U)
    (relativeProjVeroneseIso_cover_hom B 2 U) (relativeProjVeroneseIso_cover_hom A 2 U)
    (CommMon.ι_relativeProjMap ψ (fun W _ => CommMon.irrelevant_le_map_of_isIso ψ W) U)
    (quadraticVeroneseChart_naturality e hw U)

/-- Postcomposing a pullback identification with an isomorphism over the same
base amounts to precomposing the bundle map by the corresponding bundle map. -/
private theorem projectiveBundleMap_postIso {X Y : Scheme} (f : Y ⟶ X)
    (E : X.Modules) (F H : Y.Modules)
    [E.IsQuasicoherent] [F.IsQuasicoherent] [H.IsQuasicoherent]
    (φ : (Scheme.Modules.pullback f).obj E ≅ F) (ψ : F ≅ H)
    (χ : (Scheme.Modules.pullback f).obj E ≅ H) (hχ : φ.hom ≫ ψ.hom = χ.hom) :
    Scheme.Modules.projectiveBundleMap (𝟙 Y) F H
        ((Scheme.Modules.pullbackId Y).app F ≪≫ ψ).hom ≫
      Scheme.Modules.projectiveBundleMap f E F φ.hom =
    Scheme.Modules.projectiveBundleMap f E H χ.hom := by
  rw [projectiveBundleMap_comp_pullback]
  symm
  apply projectiveBundleMap_congr_pullback (Category.id_comp f)
  rw [← hχ, Iso.trans_hom, Iso.app_hom, ← Category.assoc ((Scheme.Modules.pullback (𝟙 Y)).map φ.hom),
    (Scheme.Modules.pullbackId Y).hom.naturality φ.hom]
  simp only [Functor.id_map, ← Category.assoc,
    Scheme.Modules.pseudofunctor_right_unitality_app, Scheme.Modules.pullbackCongr,
    eqToIso.hom, eqToHom_app]

/-- A commutative square of graded algebras gives a commutative square of
relative Proj maps, subject to their irrelevant ideal conditions. -/
private theorem relativeProjMap_square {T : Scheme}
    {A B C D : GradedQuasicoherentAlgebra T} (p : A ⟶ B) (q : A ⟶ C)
    (r : B ⟶ D) (s : C ⟶ D) (h : p ≫ r = q ≫ s)
    (hp : ∀ U : T.Opens, IsAffineOpen U → HomogeneousIdeal.irrelevant
      (B.obj.gradedSectionsGrading U) ≤ (HomogeneousIdeal.irrelevant
      (A.obj.gradedSectionsGrading U)).map (CommMon.gradedSectionsGradedHom p.hom U))
    (hq : ∀ U : T.Opens, IsAffineOpen U → HomogeneousIdeal.irrelevant
      (C.obj.gradedSectionsGrading U) ≤ (HomogeneousIdeal.irrelevant
      (A.obj.gradedSectionsGrading U)).map (CommMon.gradedSectionsGradedHom q.hom U))
    (hr : ∀ U : T.Opens, IsAffineOpen U → HomogeneousIdeal.irrelevant
      (D.obj.gradedSectionsGrading U) ≤ (HomogeneousIdeal.irrelevant
      (B.obj.gradedSectionsGrading U)).map (CommMon.gradedSectionsGradedHom r.hom U))
    (hs : ∀ U : T.Opens, IsAffineOpen U → HomogeneousIdeal.irrelevant
      (D.obj.gradedSectionsGrading U) ≤ (HomogeneousIdeal.irrelevant
      (C.obj.gradedSectionsGrading U)).map (CommMon.gradedSectionsGradedHom s.hom U)) :
    CommMon.relativeProjMap r.hom hr ≫ CommMon.relativeProjMap p.hom hp =
      CommMon.relativeProjMap s.hom hs ≫ CommMon.relativeProjMap q.hom hq := by
  have h' : p.hom ≫ r.hom = q.hom ≫ s.hom := congrArg InducedCategory.Hom.hom h
  have hpr : ∀ U : T.Opens, IsAffineOpen U → HomogeneousIdeal.irrelevant
      (D.obj.gradedSectionsGrading U) ≤ (HomogeneousIdeal.irrelevant
      (A.obj.gradedSectionsGrading U)).map (CommMon.gradedSectionsGradedHom (p.hom ≫ r.hom) U) := by
    intro U hU
    rw [CommMon.gradedSectionsGradedHom_comp]
    exact HomogeneousIdeal.irrelevant_le_map_comp (hp U hU) (hr U hU)
  have hqs := h' ▸ hpr
  exact (CommMon.relativeProjMap_comp _ _ hp hr hpr).symm.trans
    ((CommMon.relativeProjMap_congr h' hpr hqs).trans
      (CommMon.relativeProjMap_comp _ _ hq hs hqs))

/-- Transport a same-base bundle map across the chart comparison. -/
private theorem projectiveBundleIso_map {T : Scheme} (D D' : QuasicoherentSheaf T)
    (e : D.obj ≅ D'.obj) :
    @Scheme.Modules.projectiveBundleMap T T (𝟙 T) D.obj D'.obj
      D.property D'.property ((Scheme.Modules.pullbackId T).app D.obj ≪≫ e).hom
      (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom ((Scheme.Modules.pullbackId T).app D.obj ≪≫ e))) ≫
      (Stack.projectiveBundleIsoRelativeProj D).hom =
    (Stack.projectiveBundleIsoRelativeProj D').hom ≫
      @ProjectiveBundles.projectiveBundle.mapOfEpi T D D' e.hom inferInstance := by
  have h := (@Stack.projectiveBundleMap_relativeProjMap_transport T D D'
    ((Scheme.Modules.pullbackId T).app D.obj ≪≫ e).hom
    (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom ((Scheme.Modules.pullbackId T).app D.obj ≪≫ e)))).symm
  have he : (Scheme.Modules.pullbackId T).inv.app D.obj ≫
      ((Scheme.Modules.pullbackId T).app D.obj ≪≫ e).hom = e.hom :=
    ((Scheme.Modules.pullbackId T).app D.obj).inv_hom_id_assoc e.hom
  have congrMap (x y : D.obj ⟶ D'.obj) [Epi x] [Epi y] (hxy : x = y) :
      @ProjectiveBundles.projectiveBundle.mapOfEpi T D D' x inferInstance =
      @ProjectiveBundles.projectiveBundle.mapOfEpi T D D' y inferInstance := by
    subst y
    rfl
  have hEpi : Epi ((Scheme.Modules.pullbackId T).inv.app D.obj ≫
      ((Scheme.Modules.pullbackId T).app D.obj ≪≫ e).hom) := he.symm ▸ (inferInstance : Epi e.hom)
  exact h.trans (congrArg ((Stack.projectiveBundleIsoRelativeProj D').hom ≫ ·)
    (@congrMap _ _ hEpi (inferInstance : Epi e.hom) he))

/-- An isomorphism induces an isomorphism on the even-degree graded algebra. -/
private theorem quadraticVeroneseAlgebraMapOfIso_isIso {T : Scheme}
    {D D' : QuasicoherentSheaf T} (e : D ≅ D') :
    IsIso (quadraticVeroneseAlgebraMapOfIso e).hom := by
  let w := quadraticVeroneseAlgebraMapOfIso e
  have hw : IsIso w := by
    apply GradedQuasicoherentAlgebra.isIso_of_isIso_hom_hom_hom
    intro n
    dsimp only [w]
    erw [quadraticVeroneseAlgebraMapOfIso_component]
    exact IsIso.comp_isIso' (eqToIso (CommMon.veronese_X
      ((gradedSymmetricAlgebra T).obj D).obj 2 n)).isIso_hom
      (IsIso.comp_isIso' (GradedQuasicoherentAlgebra.isIso_hom_hom_hom
        ((gradedSymmetricAlgebra T).map e.hom) (2 * n))
        (eqToIso (CommMon.veronese_X ((gradedSymmetricAlgebra T).obj D').obj 2 n)).isIso_inv)
  exact (ObjectProperty.ι _).map_isIso w

/-- Pasting a pair of squares through a change of coordinates on either end. -/
private theorem pasteVeronese {C : Type*} [Category* C]
    {P P' Q Q' A A' B B' V V' : C} (i : P ≅ A) (j : P' ≅ A')
    (k : Q ≅ B) (l : Q' ≅ B') (x : V ≅ A) (y : V' ≅ A')
    (p : P' ⟶ P) (q : Q' ⟶ Q) (a : A' ⟶ A) (b : B' ⟶ B)
    (v : V' ⟶ V) (r : V ⟶ B) (s : V' ⟶ B')
    (hp : p ≫ i.hom = j.hom ≫ a) (hq : q ≫ k.hom = l.hom ≫ b)
    (hv : v ≫ x.hom = y.hom ≫ a) (hr : v ≫ r = s ≫ b) :
    p ≫ i.hom ≫ x.inv ≫ r ≫ k.inv = (j.hom ≫ y.inv ≫ s ≫ l.inv) ≫ q := by
  have hx : a ≫ x.inv = y.inv ≫ v := by
    apply (cancel_epi y.hom).mp
    rw [← Category.assoc, ← hv, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.hom_inv_id_assoc]
  apply (cancel_mono k.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, reassoc_of% hp, hq,
    Iso.inv_hom_id_assoc, reassoc_of% hx, hr]

/-- Naturality for an isomorphism over the identity of the base. -/
private theorem quadraticVeroneseMap_iso {T : Scheme}
    (D D' : QuasicoherentSheaf T) (u : D.obj ≅ D'.obj) :
    let D₂ : QuasicoherentSheaf T :=
      ⟨(SheafOfModules.symmetricPower T.sheaf 2).obj D.obj, inferInstance⟩
    let D₂' : QuasicoherentSheaf T :=
      ⟨(SheafOfModules.symmetricPower T.sheaf 2).obj D'.obj, inferInstance⟩
    let u₂ := (SheafOfModules.symmetricPower T.sheaf 2).mapIso u
    @Scheme.Modules.projectiveBundleMap T T (𝟙 T) D.obj D'.obj
        D.property D'.property ((Scheme.Modules.pullbackId T).app D.obj ≪≫ u).hom
        (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom ((Scheme.Modules.pullbackId T).app D.obj ≪≫ u))) ≫ quadraticVeroneseMap D =
      quadraticVeroneseMap D' ≫ @Scheme.Modules.projectiveBundleMap T T (𝟙 T) D₂.obj D₂'.obj
        D₂.property D₂'.property ((Scheme.Modules.pullbackId T).app D₂.obj ≪≫ u₂).hom
        (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom ((Scheme.Modules.pullbackId T).app D₂.obj ≪≫ u₂))) := by
  intro D₂ D₂' u₂
  let e : D ≅ D' := ObjectProperty.isoMk _ u
  let w := quadraticVeroneseAlgebraMapOfIso e
  have hw' : IsIso w.hom := quadraticVeroneseAlgebraMapOfIso_isIso e
  have h₁ := quadraticVeroneseIso_naturality e hw'
  let u₂' : D₂ ⟶ D₂' := ObjectProperty.homMk u₂.hom
  have h₂ := relativeProjMap_square (quadraticVeroneseAlgebraHom D)
    ((gradedSymmetricAlgebra T).map u₂') w
    (quadraticVeroneseAlgebraHom D') (quadraticVeroneseAlgebraHom_naturality e)
    (fun U hU ↦ HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _ fun i hi ↦
      have := quadraticVeroneseAlgebraHom_epi D i hi
      CommMon.grade_subset_range_gradedSectionsGradedHom_of_epi (quadraticVeroneseAlgebraHom D).hom U hU i)
    (@ProjectiveBundles.projectiveBundle.irrelevant_le_map_of_epi T D₂ D₂' u₂.hom inferInstance)
    (fun U _ ↦ CommMon.irrelevant_le_map_of_isIso w.hom U)
    (fun U hU ↦ HomogeneousIdeal.irrelevant_le_map_of_grade_subset_range _ fun i hi ↦
      have := quadraticVeroneseAlgebraHom_epi D' i hi
      CommMon.grade_subset_range_gradedSectionsGradedHom_of_epi (quadraticVeroneseAlgebraHom D').hom U hU i)
  have hp := projectiveBundleIso_map D D' u
  have hq := projectiveBundleIso_map D₂ D₂' u₂
  erw [ProjectiveBundles.projectiveBundle.mapOfEpi_def] at hp hq
  rw [quadraticVeroneseMap_def, quadraticVeroneseMap_def]
  exact pasteVeronese (Stack.projectiveBundleIsoRelativeProj D)
    (Stack.projectiveBundleIsoRelativeProj D') (Stack.projectiveBundleIsoRelativeProj D₂)
    (Stack.projectiveBundleIsoRelativeProj D₂')
    ((Over.forget T).mapIso (relativeProjVeroneseIso ((gradedSymmetricAlgebra T).obj D) 2))
    ((Over.forget T).mapIso (relativeProjVeroneseIso ((gradedSymmetricAlgebra T).obj D') 2))
    _ _ _ _ _ _ _ hp hq h₁ h₂

/-- Naturality for a pullback identification, obtained by factoring it into
the canonical projection and a change of coordinates on the source. -/
private theorem quadraticVeroneseMap_pullbackIso {X Y : Scheme} (f : Y ⟶ X)
    (D : QuasicoherentSheaf X) (D' : QuasicoherentSheaf Y)
    (e : (Scheme.Modules.pullback f).obj D.obj ≅ D'.obj) :
    let S : X.Modules := (SheafOfModules.symmetricPower X.sheaf 2).obj D.obj
    let N : Y.Modules := (SheafOfModules.symmetricPower Y.sheaf 2).obj D'.obj
    let c : (Scheme.Modules.pullback f).obj S ≅ (SheafOfModules.symmetricPower Y.sheaf 2).obj ((Scheme.Modules.pullback f).obj D.obj) := asIso ((Scheme.Modules.pullbackSymmetricPowerComparison f 2).app D.obj)
    let e₂ := (SheafOfModules.symmetricPower Y.sheaf 2).mapIso e
    @Scheme.Modules.projectiveBundleMap X Y f D.obj D'.obj D.property D'.property e.hom
      (@IsIso.epi_of_iso _ _ _ _ _ e.isIso_hom) ≫ quadraticVeroneseMap D =
      quadraticVeroneseMap D' ≫ Scheme.Modules.projectiveBundleMap f S N (c ≪≫ e₂).hom := by
  intro S N c e₂
  let M := (Scheme.Modules.pullback f).obj D.obj
  have : M.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback f D.obj
  let Df : QuasicoherentSheaf Y := ⟨M, inferInstance⟩
  let Mf : Y.Modules := (SheafOfModules.symmetricPower Y.sheaf 2).obj M
  have h := projectiveBundleMap_postIso f D.obj M D'.obj (Iso.refl M) e e
    (Category.id_comp _)
  have h' := projectiveBundleMap_postIso f S Mf N c e₂ (c ≪≫ e₂) (Iso.trans_hom _ _).symm
  rw [← h, Category.assoc, quadraticVeroneseMap_baseChange f D, ← Category.assoc,
    quadraticVeroneseMap_iso Df D' e, Category.assoc, h']

/-- The quadratic Veronese map commutes with the two lifted actions. -/
@[blueprint "quadratic_veronese_equivariance"]
theorem quadraticVeroneseMap_equivariant {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme}
    [SheafOfModules.IsCoherent (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))]
    (p : X ⟶ S) [ModObj G (Over.mk p)]
    (E : X.Modules) (L : CoherentLinearizationGeneral (G := G) p E) :
    letI : SheafOfModules.IsCoherent E := L.isCoherent
    letI : E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent E
    let D : TauCeti.AlgebraicGeometry.QuasicoherentSheaf X := ⟨E, inferInstance⟩
    let E₂ : X.Modules := (SheafOfModules.symmetricPower X.sheaf 2).obj E
    let L₂ := sym2Linearization p E L
    let f := quadraticVeroneseMap D
    ProjectiveBundleActionCommutation p E E₂ L L₂ f
      (quadraticVeroneseMap_overBase D) := by
  intro D E₂ L₂ f
  have : SheafOfModules.IsCoherent E := L.isCoherent
  have : E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent E
  obtain ⟨hqE, cE, hπE, hchartE, hE⟩ :=
    inducedProjectiveBundleActionGeneral_comparison_eq p E L
  obtain ⟨hqF, cF, hπF, hchartF, hF⟩ :=
    inducedProjectiveBundleActionGeneral_comparison_eq p E₂ L₂
  let q := (Over.forget S).map (snd G (Over.mk p))
  let qE := (Scheme.Modules.pullback q).obj E
  let Dq : QuasicoherentSheaf _ := ⟨qE, hqE⟩
  let qF := (Scheme.Modules.pullback q).obj E₂
  let T := (Over.forget S).obj (G ⊗ Over.mk p)
  let N : T.Modules := (SheafOfModules.symmetricPower T.sheaf 2).obj qE
  let cq : qF ≅ N := asIso ((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E)
  have hcE := chartComparison_fst q E qE (Iso.refl _) cE hπE hchartE
  have hcF := chartComparison_fst q E₂ qF (Iso.refl _) cF hπF hchartF
  let g := quadraticVeroneseMap Dq ≫
    Scheme.Modules.projectiveBundleMap (𝟙 _) qF N
      ((Scheme.Modules.pullbackId T).app qF ≪≫ cq).hom
  refine projectiveBundleActionCommutation_of_comparison_square p E E₂ L L₂ f
    (quadraticVeroneseMap_overBase D) hqE hqF cE cF hE hF g ?_ ?_
  · apply pullback.hom_ext
    · rw [Category.assoc, hcF, Category.assoc cE.hom, Stacks.CategoryTheory.Limits.pullback.map_fst, ← Category.assoc, hcE]
      dsimp only [g]
      erw [Category.assoc, projectiveBundleMap_postIso q E₂ qF _ (Iso.refl _) cq cq
        (Category.id_comp _)]
      exact (quadraticVeroneseMap_baseChange q D).symm
    · rw [Category.assoc, hπF, Category.assoc cE.hom, Stacks.CategoryTheory.Limits.pullback.map_snd, Category.comp_id, hπE]
      dsimp only [g]
      rw [Category.assoc, Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ,
        Category.comp_id]
      exact quadraticVeroneseMap_overBase Dq
  · let GX : Scheme := (Over.forget S).obj (G ⊗ Over.mk p)
    let a : GX ⟶ X := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))
    let ca : (Scheme.Modules.pullback a).obj E₂ ≅ (SheafOfModules.symmetricPower T.sheaf 2).obj ((Scheme.Modules.pullback a).obj E) := asIso ((Scheme.Modules.pullbackSymmetricPowerComparison a 2).app E)
    let e₂ := (SheafOfModules.symmetricPower GX.sheaf 2).mapIso L.pullbackIso
    have hlin : L₂.pullbackIso = ca ≪≫ e₂ ≪≫ cq.symm :=
      sym2Linearization_pullbackIso p E L
    have hcomp : L₂.pullbackIso.hom ≫ cq.hom = (ca ≪≫ e₂).hom := by
      have cancel {M N P Q : T.Modules} (i : M ≅ N) (j : N ≅ P) (k : Q ≅ P) :
          (i ≪≫ j ≪≫ k.symm).hom ≫ k.hom = (i ≪≫ j).hom := by
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact (congrArg (fun z => z.hom ≫ cq.hom) hlin).trans (cancel ca e₂ cq)
    dsimp only [g]
    rw [Category.assoc, projectiveBundleMap_postIso a E₂ qF _ L₂.pullbackIso cq
      (ca ≪≫ e₂) hcomp]
    exact quadraticVeroneseMap_pullbackIso a D Dq L.pullbackIso

end HodgeAtoms
