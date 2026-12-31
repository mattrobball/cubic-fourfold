module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.expansion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_localization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cleared_fiber.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.common_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.capped_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_functional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_ratio
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_law
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.transferred_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cover_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projective_tests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mapped_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_maps
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import StacksFrontier.AlgebraicGeometry.Varieties.BoundedDegree.Rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cover_computation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso

public noncomputable section
open CategoryTheory
open MonoidalCategory CartesianMonoidalCategory

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

set_option quotPrecheck false in
local notation "qMap" W:max => stackActionQuotientForget T (W).stack (W).action

local notation "Rep(" U ")" => (StackOver.mk (schemeStack (Over.left U)) (schemeStackMap (Over.hom U)) : StackOver S)
theorem bigJFixed_projective_composite {B C : Over S} {L M W : StackOver S}
    (b : StackOver.Hom L Rep(B)) (bM : StackOver.Hom M Rep(B)) (bW : StackOver.Hom W Rep(C))
    (f : StackOver.Hom L M) (q : StackOver.Hom M W)
    (hb : Pseudofunctor.StrongTrans.Modification (f.left.vcomp bM.left) b.left)
    (g : B ⟶ C) (hf : IsFinite g.left) (hfl : Flat g.left)
    (d : ℕ) (hd : Stacks.Morphisms.IsFiniteLocallyFreeOfRank g.left d)
    (hsq : IsTwoCartesian bM.left q.left (schemeStackMap g.left) bW.left)
    (s : ℕ) (ψ : C ≅ (standardProjectiveO1 s).1) :
    ∃ (gP : B ⟶ Over.mk (AlgebraicGeometry.ProjectiveSpace.toSpec s ℂ))
      (pF : StackOver.Hom L (projStack ℂ s)), IsFinite gP.left ∧ Flat gP.left ∧
      Stacks.Morphisms.IsFiniteLocallyFreeOfRank gP.left d ∧
      pF.left = b.left.vcomp (schemeStackMap gP.left) ∧
      ∀ (Z : Over S) (u : StackOver.Hom Rep(Z) L),
        ∃ l : Z ⟶ (standardProjectiveO1 s).1,
          schemeStackMap l.left = u.left.vcomp pF.left ∧
          schemeStackMap l.left = (((u.left.vcomp f.left).vcomp q.left).vcomp bW.left).vcomp
            (schemeStackMap ψ.hom.left) := by
  let m := g ≫ ψ.hom
  let gP : B ⟶ Over.mk (AlgebraicGeometry.ProjectiveSpace.toSpec s ℂ) :=
    Over.homMk m.left ((congrArg (fun t => m.left ≫ t)
      (standardProjectiveO1_hom_eq_projToSpec s)).symm.trans (Over.w m))
  have : IsIso ψ.hom.left := (Over.forget S).map_isIso ψ.hom
  have hw : (schemeStackMap gP.left).vcomp
      (schemeStackMap (AlgebraicGeometry.ProjectiveSpace.toSpec s ℂ)) = schemeStackMap B.hom :=
    (schemeStackMap_comp_eq _ _).symm.trans (congrArg schemeStackMap (Over.w gP))
  let k : StackOver.Hom Rep(B) (projStack ℂ s) := Over.homMk (schemeStackMap gP.left) hw
  let pF : StackOver.Hom L (projStack ℂ s) :=
    @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ b k
  refine ⟨gP, pF, ?_, ?_, Stacks.Morphisms.IsFiniteLocallyFreeOfRank.comp_isIso
    g.left ψ.hom.left d, rfl, ?_⟩
  · change IsFinite (g.left ≫ ψ.hom.left)
    infer_instance
  · change Flat (g.left ≫ ψ.hom.left)
    infer_instance
  intro Z u
  obtain ⟨l, hl, -⟩ := schemeStackHom_representation («T» := Z.left)
    (B := (standardProjectiveO1 s).1.left) (u.left.vcomp pF.left)
  have hlw : l ≫ (standardProjectiveO1 s).1.hom = Z.hom := by
    obtain ⟨_, _, hu⟩ := schemeStackHom_representation (schemeStackMap Z.hom)
    refine (hu _ ?_).trans (hu _ rfl).symm
    rw [schemeStackMap_comp_eq, ← hl, standardProjectiveO1_hom_eq_projToSpec]
    exact (Over.w (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ u pF)).symm
  refine ⟨Over.homMk l hlw, hl.symm, hl.symm.trans ?_⟩
  obtain ⟨e⟩ := bigJFixed_square_cell (A := M.X) (B := schemeStack B.left)
    (C := W.X) (D := schemeStack C.left) hsq
  have eqQ := hom_schemeStack_eq_of_iso (X := M.X) («S» := C.left) e
  have eqB : f.left.vcomp bM.left = b.left :=
    strongTrans_eq_of_pt (P := yoneda.obj B.left) fun V x =>
      Discrete.eq_of_hom
        (X := (((f.left.vcomp bM.left).app ⟨Opposite.op V⟩).toFunctor.obj x).down)
        (Y := ((b.left.app ⟨Opposite.op V⟩).toFunctor.obj x).down)
        ((hb.app ⟨Opposite.op V⟩).toNatTrans.app x)
  have assoc : ∀ {A B C D : StackInGroupoids.{0}} (a : StackInGroupoids.Hom A B)
      (b : StackInGroupoids.Hom B C) (c : StackInGroupoids.Hom C D),
      (a.vcomp b).vcomp c = a.vcomp (b.vcomp c) :=
    fun a b c => Category.assoc (obj := StackInGroupoids.{0}) a b c
  change u.left.vcomp (b.left.vcomp (schemeStackMap (g.left ≫ ψ.hom.left))) = _
  rw [schemeStackMap_comp_eq, ← eqB, assoc f.left bM.left,
    assoc (u.left.vcomp f.left) q.left bW.left, eqQ]
  simp only [assoc]

end HodgeAtoms
