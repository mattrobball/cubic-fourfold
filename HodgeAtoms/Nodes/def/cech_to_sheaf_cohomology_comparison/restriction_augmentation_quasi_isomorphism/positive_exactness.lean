module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Injective
public import Mathlib.Topology.Sheaves.Sheaf
import StacksFrontier.Topology.Sheaves.Cohomology.CechAcyclicity.FlasqueCechVanishing
import StacksFrontier.Topology.Sheaves.Cohomology.CechAcyclicity.InjectiveSheavesRestrictOnto

public section
open CategoryTheory TopologicalSpace CategoryTheory.Limits
universe u v w
namespace HodgeAtoms
/-- An injective sheaf has an exact Čech complex in every positive degree, for any family of opens. -/
@[blueprint "injective_sheaf_cech_positive_exact"]
theorem injectiveSheafCechPositiveExact
    (X : TopCat.{u}) (A : Type v) (U : A → Opens X)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max v w}) [Injective F]
    (n : ℕ) : ((CategoryTheory.cechComplexFunctor U).obj F.obj).ExactAt (n + 1) := by
  let U' : ULift.{w} A → Opens X := fun i => U i.down
  have hfl : TopCat.Sheaf.IsFlasque (X := X) F := by
    have hinj : @Injective (TopCat.Sheaf AddCommGrpCat.{max v w} X) _ F := by assumption
    refine ⟨fun {V W} i => ?_⟩
    rw [AddCommGrpCat.epi_iff_surjective]
    exact @Stacks.Cohomology.InjectiveRestriction.injective_abelian_restriction_surjective
      X F hinj _ _ (leOfHom i.unop)
  have hzero' : IsZero (((CategoryTheory.cechComplexFunctor U').obj F.obj).homology (n + 1)) :=
    @Stacks.Cohomology.FlasqueCech.isZero_cechComplex_homology_of_isFlasque
      X (ULift.{w} A) F (⨆ i, U' i) U' rfl hfl (n + 1) (Nat.succ_pos n)
  have hInter : ∀ {m : ℕ} (x : Fin m → ULift.{w} A),
      Stacks.CategoryTheory.CechComplex.inter.{max v w, u, u} U' x =
        Stacks.CategoryTheory.CechComplex.inter.{v, u, u} U (fun a => (x a).down) := fun x => by
    simp [Stacks.CategoryTheory.CechComplex.inter_eq_iInf, U']
  let e : (CategoryTheory.cechComplexFunctor U).obj F.obj ≅
      (CategoryTheory.cechComplexFunctor U').obj F.obj :=
    HomologicalComplex.Hom.isoOfComponents
      (fun m =>
        { hom := Stacks.CategoryTheory.CechComplex.lift U' F.obj fun x =>
            Stacks.CategoryTheory.CechComplex.π U F.obj m (fun a => (x a).down) ≫
              F.obj.map (eqToHom (congrArg Opposite.op (hInter x)))
          inv := Stacks.CategoryTheory.CechComplex.lift U F.obj fun x =>
            Stacks.CategoryTheory.CechComplex.π U' F.obj m (fun a => ULift.up (x a)) ≫
              F.obj.map (eqToHom (congrArg Opposite.op (hInter (fun a => ULift.up (x a))).symm))
          hom_inv_id := Stacks.CategoryTheory.CechComplex.hom_ext U F.obj fun x => by
            rw [Category.assoc, Stacks.CategoryTheory.CechComplex.lift_comp_π,
              ← Category.assoc, Stacks.CategoryTheory.CechComplex.lift_comp_π,
              Category.assoc, ← F.obj.map_comp, eqToHom_trans, eqToHom_refl,
              F.obj.map_id, Category.comp_id, Category.id_comp]
          inv_hom_id := Stacks.CategoryTheory.CechComplex.hom_ext U' F.obj fun x => by
            rw [Category.assoc, Stacks.CategoryTheory.CechComplex.lift_comp_π,
              ← Category.assoc, Stacks.CategoryTheory.CechComplex.lift_comp_π,
              Category.assoc, ← F.obj.map_comp, eqToHom_trans, eqToHom_refl,
              F.obj.map_id, Category.comp_id, Category.id_comp] })
      (fun m k hmk => by
        subst hmk
        refine Stacks.CategoryTheory.CechComplex.hom_ext U' F.obj fun x => ?_
        dsimp only
        rw [Category.assoc, Category.assoc, Stacks.CategoryTheory.CechComplex.lift_comp_π,
          Stacks.CategoryTheory.CechComplex.d_comp_π,
          ← Category.assoc (((cechComplexFunctor U).obj F.obj).d m (m + 1)),
          Stacks.CategoryTheory.CechComplex.d_comp_π,
          Preadditive.comp_sum, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.assoc,
          ← Category.assoc (Stacks.CategoryTheory.CechComplex.lift _ _ _),
          Stacks.CategoryTheory.CechComplex.lift_comp_π,
          Category.assoc, ← F.obj.map_comp, ← F.obj.map_comp]
        congr 2)
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact IsZero.of_iso hzero'
    ((HomologicalComplex.homologyFunctor AddCommGrpCat.{max v w} (ComplexShape.up ℕ) (n + 1)).mapIso e)
end HodgeAtoms
