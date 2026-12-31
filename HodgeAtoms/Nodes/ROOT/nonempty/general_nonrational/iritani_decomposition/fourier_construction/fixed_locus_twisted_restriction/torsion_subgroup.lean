module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torsion_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.finite_tests
import Mathlib.GroupTheory.Torsion
import Mathlib.Algebra.Group.Units.Hom
public section
open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.SplitTorus
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "T" => Grp.X (groupScheme ℂ (ULift.{0} (Fin 1)))

set_option backward.isDefEq.respectTransparency false in
/-- The entire fixed functor of a rank-one torus on a Noetherian
separated complex scheme is already the fixed functor of a finite group. -/
theorem bigJFixed_torsion_subgroup (Y : Over S) [IsNoetherian Y.left]
    [IsSeparated Y.hom] [ModObj T Y] :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (σ : G →* Aut Y),
      ∀ (U : Over S) (f : U ⟶ Y), f ∈ (fixedPointFunctor T Y).obj (op U) ↔
        ∀ g, f ≫ (σ g).asIso.hom = f := by
  let B := Over.mk (𝟙 S)
  let A := B ⟶ T
  let L := CommGroup.torsion A
  have : TauCeti.Group.IsLocallyFinite L := by
    apply TauCeti.Group.isLocallyFinite_iff_isMulTorsion.mpr
    intro g
    obtain ⟨n,hn,hg⟩ := isOfFinOrder_iff_pow_eq_one.mp (show IsOfFinOrder (g.val : A) from g.property)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,Subtype.ext hg⟩
  let τ : L →* End Y :=
    { toFun := fun g => End.of ((toUnit Y ≫ g.val) • (𝟙 Y))
      map_one' := by
        apply End.ext
        change (toUnit Y ≫ (1 : A)) • (𝟙 Y) = 𝟙 Y
        rw [MonObj.comp_one,one_smul]
      map_mul' := by
        intro g h
        apply End.ext
        change (toUnit Y ≫ (g.val * h.val)) • (𝟙 Y) =
          ((toUnit Y ≫ h.val) • (𝟙 Y)) ≫ ((toUnit Y ≫ g.val) • (𝟙 Y))
        rw [MonObj.comp_mul,mul_smul,ModObj.comp_smul,← Category.assoc,comp_toUnit,Category.comp_id] }
  obtain ⟨H,fin,test⟩ := bigJFixed_finite_tests Y (fun g => (τ g).asHom)
  let σ := (Aut.unitsEndEquivAut Y).toMonoidHom.comp (τ.toHomUnits.comp H.subtype)
  refine ⟨H,inferInstance,fin,σ,?_⟩
  intro U f
  have eval (g : L) : f ≫ (τ g).asHom = (toUnit U ≫ g.val) • f := by
    change f ≫ ((toUnit Y ≫ g.val) • 𝟙 Y) = _
    rw [ModObj.comp_smul,← Category.assoc,comp_toUnit,Category.comp_id]
  constructor
  · intro hf g
    change f ≫ (τ g.val).asHom = _
    rw [eval,Hom.smul_def]
    change MonoidalCategory.whiskerLeft T f ≫ ModObj.smul (M := T) (X := Y) = snd T U ≫ f at hf
    have h := congrArg (fun a => CartesianMonoidalCategory.lift (toUnit U ≫ g.val.val) (𝟙 U) ≫ a) hf
    simpa [CartesianMonoidalCategory.lift_whiskerLeft_assoc] using h
  · intro h
    apply bigJFixed_torsion_family U Y f
    intro g hg
    exact (eval ⟨g,hg⟩).symm.trans (test U f h _)
end HodgeAtoms
