module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_images
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.dual_weight_support

import StacksFrontier.Algebra.Homology.InternalHomComplex
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open MonoidalCategory MonoidalClosed
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- Dual projections resolve the identity and intertwine a diagonal
bundle endomorphism with its scalar on each summand. -/
theorem seidelDualSumProjections {D : Scheme.{0}} {J : Type} [Fintype J]
    (V : J → FiniteLocallyFreeSheaf D) (x : J → Γ(D, ⊤)) :
    let scf := fun j => Scheme.Modules.globalSectionsSmul (V j).obj (x j)
    let scFLS : ∀ j, V j ⟶ V j := fun j => ObjectProperty.homMk (scf j)
    let SF := biproduct V
    let τ : SF.dual.obj ⟶ SF.dual.obj := (pre (biproduct.map scFLS).hom).app (𝟙_ D.Modules)
    ∃ (r : ∀ j, SF.dual.obj ⟶ (V j).dual.obj) (m : ∀ j, (V j).dual.obj ⟶ SF.dual.obj),
      (∑ j, r j ≫ m j = 𝟙 _) ∧
      ∀ j, τ ≫ r j = r j ≫ Scheme.Modules.globalSectionsSmul (V j).dual.obj (x j) := by
  classical
  intro scf scFLS SF τ
  let Smod := SF.obj
  have hd_comp : ∀ {X Y Z : D.Modules} (f : X ⟶ Y) (g : Y ⟶ Z),
      (pre (f ≫ g)).app (𝟙_ D.Modules) =
        (pre g).app (𝟙_ D.Modules) ≫ (pre f).app (𝟙_ D.Modules) := by
    intro X Y Z f g
    rw [MonoidalClosed.pre_map, CategoryTheory.NatTrans.comp_app]
  have hd_id : ∀ {X : D.Modules}, (pre (𝟙 X)).app (𝟙_ D.Modules) = 𝟙 _ := by
    intro X
    rw [MonoidalClosed.pre_id, CategoryTheory.NatTrans.id_app]
  have hd_zero : ∀ {X Y : D.Modules}, (pre (0 : X ⟶ Y)).app (𝟙_ D.Modules) = 0 := by
    intro X Y
    have h := pre_add_app_unit (0 : X ⟶ Y) (0 : X ⟶ Y)
    simp only [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hd_sum : ∀ {X Y : D.Modules} (s : Finset J) (f : J → (X ⟶ Y)),
      (pre (∑ i ∈ s, f i)).app (𝟙_ D.Modules) =
        ∑ i ∈ s, (pre (f i)).app (𝟙_ D.Modules) := by
    intro X Y s f
    classical
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact hd_zero
    | insert a s ha ih => simp only [Finset.sum_insert ha, pre_add_app_unit, ih]
  have hFLS : ∑ j, Limits.biproduct.π (fun j => V j) j ≫
      Limits.biproduct.ι (fun j => V j) j = 𝟙 SF := by
    apply Limits.biproduct.hom_ext'
    intro i
    rw [Preadditive.comp_sum, Category.comp_id,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hjk => by
        rw [← Category.assoc, Limits.biproduct.ι_π_ne _ hjk.symm, Limits.zero_comp])]
    rw [← Category.assoc, Limits.biproduct.ι_π_self, Category.id_comp]
  have hsum : ∑ j, (Limits.biproduct.π (fun j => V j) j).hom ≫
      (Limits.biproduct.ι (fun j => V j) j).hom = 𝟙 Smod := by
    have hmap : (∑ j, Limits.biproduct.π (fun j => V j) j ≫
          Limits.biproduct.ι (fun j => V j) j).hom =
        ∑ j, (Limits.biproduct.π (fun j => V j) j).hom ≫
          (Limits.biproduct.ι (fun j => V j) j).hom := by
      rw [← CategoryTheory.ObjectProperty.ι_map, CategoryTheory.Functor.map_sum]
      exact Finset.sum_congr rfl fun j _ => by
        simp [CategoryTheory.ObjectProperty.ι_map,
          CategoryTheory.ObjectProperty.FullSubcategory.comp_hom]
    rw [← hmap, hFLS]
    rfl
  have hιmap : ∀ j, (Limits.biproduct.ι (fun j => V j) j).hom ≫
      (Limits.biproduct.map scFLS).hom =
      scf j ≫ (Limits.biproduct.ι (fun j => V j) j).hom :=
    fun j => congrArg (fun f => f.hom) (Limits.biproduct.ι_map scFLS j)
  refine ⟨fun j => (pre (biproduct.ι V j).hom).app (𝟙_ D.Modules),
    fun j => (pre (biproduct.π V j).hom).app (𝟙_ D.Modules), ?_, ?_⟩
  · have he := hd_sum Finset.univ (fun j => (biproduct.π V j).hom ≫ (biproduct.ι V j).hom)
    rw [hsum, hd_id] at he
    simp only [hd_comp] at he
    exact he.symm
  · intro j
    unfold τ
    rw [← hd_comp, hιmap, hd_comp]
    unfold scf
    rw [Scheme.Modules.pre_globalSectionsSmul, Scheme.Modules.ihom_map_globalSectionsSmul]

end HodgeAtoms
