module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torsion_dense
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.scheme_fixed_locus.fixed_point_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dense_sections

public section
open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.SplitTorus
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "T" => Grp.X (groupScheme ℂ (ULift.{0} (Fin 1)))

set_option backward.isDefEq.respectTransparency false in
/-- Constant torsion tests characterize a fixed family even over a
nonreduced parameter scheme. -/
theorem bigJFixed_torsion_family (U Y : Over S) [IsSeparated Y.hom] [ModObj T Y]
    (m : U ⟶ Y)
    (h : ∀ g : Over.mk (𝟙 S) ⟶ T, IsOfFinOrder g → (toUnit U ≫ g) • m = m) :
    m ∈ (fixedPointFunctor T Y).obj (op U) := by
  let a := MonoidalCategory.whiskerLeft T m ≫ ModObj.smul (M := T) (X := Y)
  let b := snd T U ≫ m
  change a = b
  let B := MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup (ULift.{0} (Fin 1)))
  let H := (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of ℂ))
  let eG : (TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))).X ≅ H := by
    rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_def]
    refine Over.isoMk (eqToIso (TauCeti.hopfSpec_obj_X_left ℂ
      (TauCeti.DiagonalizableGroup.coordinateRing ℂ
        (TauCeti.SplitTorus.characterGroup (ULift.{0} (Fin 1)))).obj)) ?_
    change eqToHom (TauCeti.hopfSpec_obj_X_left ℂ
      (TauCeti.DiagonalizableGroup.coordinateRing ℂ
        (TauCeti.SplitTorus.characterGroup (ULift.{0} (Fin 1)))).obj) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) = _
    exact (TauCeti.hopfSpec_obj_X_hom ℂ
      (TauCeti.DiagonalizableGroup.coordinateRing ℂ
        (TauCeti.SplitTorus.characterGroup (ULift.{0} (Fin 1)))).obj).symm
  apply (cancel_epi (MonoidalCategory.whiskerRight eG.inv U)).mp
  let J := {g : Over.mk (𝟙 S) ⟶ T // IsOfFinOrder g}
  let l : J → (𝟙_ (Over S) ⟶ H) := fun g => g.val ≫ eG.hom
  have hd : DenseRange (fun g : J => g.val.left (IsLocalRing.closedPoint ℂ)) := by
    apply bigJFixed_torsion_dense.mono
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨⟨g,hg⟩,rfl⟩
  have hh : Dense (Set.range fun g => (l g).left (IsLocalRing.closedPoint ℂ)) := by
    have : IsIso eG.hom.left := inferInstanceAs (IsIso ((Over.forget _).map eG.hom))
    exact eG.hom.left.surjective.denseRange.comp hd eG.hom.left.continuous
  apply bigJFixed_dense_sections l hh Y U
  intro g
  have he : l g ≫ eG.inv = g.val := by simp [l]
  rw [CartesianMonoidalCategory.lift_whiskerRight_assoc,
    CartesianMonoidalCategory.lift_whiskerRight_assoc, Category.assoc, he]
  unfold a b
  rw [← Category.assoc,CartesianMonoidalCategory.lift_whiskerLeft,Category.id_comp,
    ← Category.assoc _ (snd T U),CartesianMonoidalCategory.lift_snd,Category.id_comp]
  exact h g.val g.property

end HodgeAtoms
