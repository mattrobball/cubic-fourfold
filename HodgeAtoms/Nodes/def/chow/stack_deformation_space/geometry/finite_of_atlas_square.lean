module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_atlas_lift
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.is_finite_type
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.isom_closed_of_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.proper_space_hom_comp_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_space_algebraic
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `f : Y ⟶ X` be a morphism of stacks over `B` with `X` separated Deligne–Mumford of finite
type, `t : h_U ⟶ X` an étale atlas and `a : h_V ⟶ Y`, `g : V ⟶ U` a 2-Cartesian square over `t`
with `g` separated, quasi-compact and locally of finite type. Then `Y` is separated
Deligne–Mumford of finite type over `B`. -/
@[blueprint "representable_over_separated_dm_finite_type"]
theorem isSeparatedDMFiniteType_of_atlas_square {B : Scheme.{u}} (X Y : StackOver B)
    (hX : IsSeparatedDMFiniteType X) (f : StackOver.Hom Y X) {U V : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack U) X.X)
    (htE : IsRepresentableWith (HoldsViaSome @Etale) t)
    (htS : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (htsm : IsRepresentableWith (HoldsViaSome @Smooth) t)
    [QuasiCompact (X.atlasStr ⟨U, t, htsm, htS⟩)]
    [LocallyOfFiniteType (X.atlasStr ⟨U, t, htsm, htS⟩)]
    (g : V ⟶ U) [IsSeparated g] [QuasiCompact g] [LocallyOfFiniteType g]
    (a : StackInGroupoids.Hom (schemeStack V) Y.X)
    (hsq : IsTwoCartesian a (schemeStackMap g) f.left t) :
    IsSeparatedDMFiniteType Y := by
  have haE : IsRepresentableWith (HoldsViaSome @Etale) a :=
    isRepresentableWith_fst_of_isTwoCartesian hsq htE
  have haS : IsRepresentableWith (HoldsViaSome @Surjective) a :=
    isRepresentableWith_fst_of_isTwoCartesian hsq htS
  have haSm : IsRepresentableWith (HoldsViaSome @Smooth) a :=
    ⟨haE.1, haE.2.1, fun T s => by
      obtain ⟨R, π, hπ⟩ := haE.2.2 T s
      exact ⟨R, π, @AlgebraicGeometry.Etale.instSmooth _ _ _ hπ⟩⟩
  -- the diagonal
  have hdiag : ∀ (W : Scheme.{u}) (w : StackInGroupoids.Hom (schemeStack W) Y.X),
      IsRepresentableWith (fun _ _ _ => True) w := by
    have hjoint : ∀ (T : Scheme.{u}) (s : StackInGroupoids.Hom (schemeStack T) X.X) (x : T),
        ∃ (_ : PUnit.{u+1}) (R : SpaceRep t s) (y : Points R.space),
          Points.map R.toBase y = schemePoint T x := by
      intro T s x
      obtain ⟨R, π, hπ⟩ := htS.2.2 T s
      have : Surjective (yoneda.preimage (π.a ≫ R.toBase)) := hπ
      obtain ⟨y, hy⟩ := (yoneda.preimage (π.a ≫ R.toBase)).surjective x
      refine ⟨PUnit.unit, R, Points.map π.a (schemePoint π.U y), ?_⟩
      rw [← pointsMap_comp, show π.a ≫ R.toBase = yoneda.map (yoneda.preimage (π.a ≫ R.toBase))
        from (yoneda.map_preimage _).symm, schemePoint_map]
      exact congrArg _ hy
    obtain ⟨cell, hlift⟩ := hsq.exists_lift_isEquivalence
    let L : StackInGroupoids.Hom (schemeStack V) (twoFibreProductStack f.left t) :=
      TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f.left t a (schemeStackMap g) cell
    exact representable_of_etale_local hX.1.isAlgebraicStack (fun _ : PUnit.{u+1} => U)
      (fun _ => t) (fun _ => htE) hjoint f.left (fun _ => by
        have : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, (L.app b).toFunctor.IsEquivalence :=
          fun ⟨b⟩ => hlift b
        exact (isArtinStack_equivalence_invariant L.equivalenceOfIsEquivalence).mp
          (algebraicSpace_isArtinStack (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj V)))
  have hAlg : IsAlgebraicStack Y.X := by
    exact ⟨hdiag, ⟨{ U := V, map := a, isSmooth := haSm, isSurjective := haS }⟩⟩
  obtain ⟨cell, -⟩ := hsq.exists_lift_isEquivalence
  have hstr : Y.atlasStr ⟨V, a, haSm, haS⟩ = g ≫ X.atlasStr ⟨U, t, htsm, htS⟩ := by
    refine (StackOver.Hom.str_app f V _).symm.trans ?_
    refine (StacksBridge.str_eq_of_hom X
      ((cell.hom.as.app (.mk (op V))).toNatTrans.app
        (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩))).trans ?_
    have h := StacksBridge.str_atlasMap X ⟨U, t, htsm, htS⟩ V g
    refine Eq.trans ?_ h
    change X.str ((t.app (.mk (op V))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (V ⟶ U)) from ⟨⟨𝟙 V ≫ g⟩⟩)) = _
    rw [Category.id_comp]
  have hfin : dmFiniteTypeProperStacks.IsFiniteTypeStack Y := by
    refine ⟨hAlg, ⟨⟨V, a, haSm, haS⟩, ?_, ?_⟩⟩
    · rw [hstr]; infer_instance
    · rw [hstr]; infer_instance
  have hsep : dmFiniteTypeProperStacks.IsSeparatedStack Y := by
    refine ⟨hAlg, fun T a1 b1 hab R => ?_⟩
    let A : SmoothAtlas Y.X.toSchPseudofunctor := ⟨V, a, haSm, haS⟩
    let W := Limits.pullback (Y.atlasStr A) (Y.atlasStr A)
    let v₁ : W ⟶ V := Limits.pullback.fst _ _
    let v₂ : W ⟶ V := Limits.pullback.snd _ _
    let α : StackInGroupoids.Hom (schemeStack W) Y.X := (schemeStackMap v₁).vcomp a
    let β : StackInGroupoids.Hom (schemeStack W) Y.X := (schemeStackMap v₂).vcomp a
    obtain ⟨R₀, -⟩ := (hAlg.diagonal W α).2.2 W β
    obtain ⟨R', -⟩ := (hX.1.isAlgebraicStack.diagonal W (α.vcomp f.left)).2.2 W (β.vcomp f.left)
    have hat : ∀ (v : W ⟶ V), X.str ((f.left.app (.mk (op W))).toFunctor.obj
        ((a.app (.mk (op W))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W ⟶ V)) from ⟨⟨v⟩⟩))) = v ≫ Y.atlasStr A := fun v =>
      (StackOver.Hom.str_app f W _).trans (StacksBridge.str_atlasMap Y A W v)
    have hR' : IsProperHom R'.isomToBase := by
      refine hX.2.1.2 W _ _ ?_ R'
      change X.str ((f.left.app (.mk (op W))).toFunctor.obj
          ((a.app (.mk (op W))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W ⟶ V)) from ⟨⟨𝟙 W ≫ v₁⟩⟩))) =
        X.str ((f.left.app (.mk (op W))).toFunctor.obj
          ((a.app (.mk (op W))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W ⟶ V)) from ⟨⟨𝟙 W ≫ v₂⟩⟩)))
      rw [hat, hat, Category.id_comp, Category.id_comp]
      exact Limits.pullback.condition
    obtain ⟨i, hi, hfac⟩ := exists_isClosedImmersion_isomSpace_of_square f.left t g a hsq α v₂ R₀ R'
    have hR₀ : IsProperHom R₀.isomToBase :=
      hfac ▸ isProperHom_comp_closedImmersion i R'.isomToBase
        (relativeDiagonalTest_isomSpace_algebraic R₀) (relativeDiagonalTest_isomSpace_algebraic R')
        hi hR'
    obtain ⟨T', e, φ, he, hes, ha, hb⟩ := StacksBridge.exists_etale_cover_atlas_pair Y A a1 b1 hab
    exact StacksBridge.isProperHom_isomToBase_of_etale_cover R e he hes φ R₀ hR₀ ha hb
  exact ⟨⟨hAlg, V, a, haE, haS⟩, hsep, hfin⟩

end HodgeAtoms.Stack
