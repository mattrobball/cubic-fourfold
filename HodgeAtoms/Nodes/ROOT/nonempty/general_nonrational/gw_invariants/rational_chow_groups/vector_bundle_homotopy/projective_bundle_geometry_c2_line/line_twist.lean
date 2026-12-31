module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.finite_locally_free_twist_cancel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_dual_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_dual_tensor_nat_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_line.dual_twist
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.finite_locally_free_twist_cancel.api
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.AlgebraicGeometry.LineBundle.Dual

public section

open AlgebraicGeometry CategoryTheory Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The isomorphism `(A ⊗ L)^∨ ≅ A^∨ ⊗ L^∨` is natural in `A`. -/
theorem finiteLocallyFree_dualTensorIso_naturality_left {T : Scheme.{u}}
    {A B : FiniteLocallyFreeSheaf T} (f : A ⟶ B) (L : FiniteLocallyFreeSheaf T) :
    FiniteLocallyFreeSheaf.dualFunctor.map (f ▷ L).op ≫ (finiteLocallyFree_dualTensorIso A L).hom =
      (finiteLocallyFree_dualTensorIso B L).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map f.op ▷ L.dual := by
  have hn := finiteLocallyFree_dualTensorIso_naturality_hom f (𝟙 L)
  have h₁ : f ⊗ₘ 𝟙 L = f ▷ L := MonoidalCategory.tensorHom_id f L
  rw [h₁] at hn
  refine hn.trans (congrArg ((finiteLocallyFree_dualTensorIso B L).hom ≫ ·) ?_)
  have h₂ : FiniteLocallyFreeSheaf.dualFunctor.map (𝟙 L).op =
      𝟙 (FiniteLocallyFreeSheaf.dualFunctor.obj (op L)) := CategoryTheory.Functor.map_id _ _
  rw [h₂]
  exact MonoidalCategory.tensorHom_id _ _

/-- If the quotient `q'` of `(E ⊗ L)^∨` is the quotient `q` of `E^∨` twisted by `L^∨`, then the
dual subsheaf of `E ⊗ L` is the dual subsheaf of `E` twisted by `L`. -/
theorem exists_dual_line_twist {T : Scheme.{u}} (E L Λ Λ' : FiniteLocallyFreeSheaf T)
    (q : E.dual ⟶ Λ) (q' : (E ⊗ L).dual ⟶ Λ') (ψ : Λ' ≅ Λ ⊗ L.dual)
    (h : q' ≫ ψ.hom = (finiteLocallyFree_dualTensorIso E L).hom ≫ q ▷ L.dual) :
    ∃ j : Λ'.dual ≅ Λ.dual ⊗ L,
      FiniteLocallyFreeSheaf.dualFunctor.map (X := op Λ') (Y := op (E ⊗ L).dual) q'.op ≫
          (FiniteLocallyFreeSheaf.evalIso (E ⊗ L)).inv =
        j.hom ≫ (FiniteLocallyFreeSheaf.dualFunctor.map (X := op Λ) (Y := op E.dual) q.op ≫
          (FiniteLocallyFreeSheaf.evalIso E).inv) ▷ L := by
  have : (FiniteLocallyFreeSheaf.dualFunctor (X := T)).IsEquivalence :=
    inferInstanceAs (FiniteLocallyFreeSheaf.dualEquiv (X := T)).inverse.IsEquivalence
  exact HodgeAtoms.exists_dual_twist_iso (FiniteLocallyFreeSheaf.dualFunctor (X := T))
    FiniteLocallyFreeSheaf.evalIso (fun f => FiniteLocallyFreeSheaf.evalIso_naturality f)
    (fun X => FiniteLocallyFreeSheaf.evalIso_hom_dual_comp_dualFunctor_map X)
    (fun A => finiteLocallyFree_dualTensorIso A L)
    (fun f => finiteLocallyFree_dualTensorIso_naturality_left f L) q q' ψ h

/-- The cancellation morphism `(F ⊗ L) ⊗ L^∨ ⟶ F` is natural in `F`. -/
theorem finiteLocallyFree_twistCancel_naturality {T : Scheme.{u}}
    {F F' : FiniteLocallyFreeSheaf T} (f : F ⟶ F') (L : FiniteLocallyFreeSheaf T) :
    (f ▷ L).hom ▷ L.dual.obj ≫ finiteLocallyFree_twistCancel F' L =
      finiteLocallyFree_twistCancel F L ≫ f.hom := by
  have hμ : (f ▷ L).hom ≫
        (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι F' L).inv =
      (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι F L).inv ≫
        f.hom ▷ L.obj :=
    Functor.OplaxMonoidal.δ_natural_left (Scheme.Modules.isFiniteLocallyFree T).ι f L |>.symm
  rw [finiteLocallyFree_twistCancel_eq F' L _ rfl, finiteLocallyFree_twistCancel_eq F L _ rfl,
    ← MonoidalCategory.comp_whiskerRight_assoc, hμ, MonoidalCategory.comp_whiskerRight_assoc,
    MonoidalCategory.associator_naturality_left_assoc,
    ← MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.rightUnitor_naturality]
  simp only [Category.assoc]

/-- The cancellation morphism `(F ⊗ L) ⊗ L^∨ ⟶ F` is an isomorphism when `L` has rank one. -/
theorem isIso_finiteLocallyFree_twistCancel {T : Scheme.{u}}
    (F L : FiniteLocallyFreeSheaf T) (hL : ∀ t, FiniteLocallyFreeSheaf.rank L t = 1) :
    IsIso (finiteLocallyFree_twistCancel F L) := by
  have : SheafOfModules.isInvertible T L.obj :=
    (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one L).mpr hL
  have hev : IsIso ((ihom.ev L.obj).app (𝟙_ T.Modules)) :=
    SheafOfModules.isIso_evaluation_dual_of_isInvertible (R := T.sheaf) L.obj
  obtain ⟨ev, hev'⟩ : ∃ ev : L.obj ⊗ L.dual.obj ⟶ 𝟙_ T.Modules,
    ev = (ihom.ev L.obj).app (𝟙_ T.Modules) := ⟨_, rfl⟩
  have : IsIso ev := by rw [hev']; exact hev
  rw [finiteLocallyFree_twistCancel_eq F L ev hev']
  infer_instance

/-- With the data of `exists_dual_line_twist` and `L` of rank one, the dual subsheaf of `E ⊗ L`
twisted by `L^∨` is the dual subsheaf of `E`, compatibly with the cancellation morphism. -/
theorem exists_line_twistCancel_iso {T : Scheme.{u}} {E L Q Q' : FiniteLocallyFreeSheaf T}
    (hL : ∀ t, FiniteLocallyFreeSheaf.rank L t = 1) (i : Q ⟶ E) (i' : Q' ⟶ E ⊗ L) (j : Q' ≅ Q ⊗ L)
    (h : i' = j.hom ≫ i ▷ L) :
    ∃ l : Q'.obj ⊗ L.dual.obj ≅ Q.obj,
      l.hom ≫ i.hom = i'.hom ▷ L.dual.obj ≫ finiteLocallyFree_twistCancel E L := by
  subst h
  have := isIso_finiteLocallyFree_twistCancel Q L hL
  refine ⟨MonoidalCategory.whiskerRightIso
    ((Scheme.Modules.isFiniteLocallyFree T).ι.mapIso j) L.dual.obj ≪≫
      asIso (finiteLocallyFree_twistCancel Q L), ?_⟩
  rw [Iso.trans_hom, asIso_hom, Category.assoc, ← finiteLocallyFree_twistCancel_naturality,
    ObjectProperty.FullSubcategory.comp_hom, MonoidalCategory.comp_whiskerRight, Category.assoc]
  rfl

end HodgeAtoms.Stack
