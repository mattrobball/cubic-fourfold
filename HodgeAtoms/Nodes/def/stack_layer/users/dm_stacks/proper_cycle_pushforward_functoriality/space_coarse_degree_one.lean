module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.is_coarse_image_weight
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ProperPushforwardCyclesInDimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.is_coarse_image_weight.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.selected_coarse_ambient_square
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_restriction_square
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.degree_over_image_square
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.restriction_chart_generic_degree
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.weight_inclusion_generic_point
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.coarse_dense_affine_finite_type
import StacksFrontier.AlgebraicGeometry.Size.FiniteType
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-!
# Coarse degree along one coarse morphism

One-morphism step of
`def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_coarse_data_tuple`:
given separated finite-type Deligne-Mumford stacks `X, Y` over `Spec K`, a morphism
`p : X ⟶ Y`, a dimension situation `D` over `Spec K`, good algebraic spaces `X', Y'`
identified with the restrictions of coarse moduli spaces `MX, MY` of `X, Y` to the big
fppf site of `D`, a morphism `f : X' ⟶ Y'` corresponding under those identifications to
the induced coarse morphism `fM : MX ⟶ MY` (so `πY` after `p` is isomorphic, by an
invertible modification, to `fM` after the coarse map `πX` — a morphism-level tie, not
only an equality on points), bijections between the integral closed substacks of
dimension `k` of `X, Y` and the integral closed subspaces of `δ`-dimension `k`, and
homeomorphisms of point spaces identifying the point set of each attached subspace with
the closure of the image of the substack and intertwining `f` with `p`, together with
the clauses pinning those homeomorphisms to the coarse maps `πX, πY` on field-valued
points (the `repX`, `repY` clauses: on a field-valued point the homeomorphism is the
map on points induced by `αX.hom`, resp. `αY.hom`, applied to the class represented by
the image under the coarse map, with base point read off through `qMX`, resp. `qMY`)
and positive rational coarse image weights `mX, mY` specified by
`isCoarseImageWeight` (the generic degree of the selected coarse space of each
generator over its reduced image in the ambient coarse space), then for a
generator `W` of dimension `k`, an integral closed substack `V`, a proper
reduced-image morphism `r : W ⟶ V` over `p` with coarse degree `d`: if `V` has
dimension `k` then `mX W` times the degree of the subspace attached to `W` over its
integral closed image along `f`, read in `ℚ`, equals `d` times `mY V`. The weights are
essential for non-tame stacks: the coarse space of a closed substack need not be its
image in the ambient coarse space, and the map between them can be purely inseparable
(the `Z/p` shear on the plane in characteristic `p` restricts to `n = y^p` on coarse
spaces), so the unweighted equality is false in general. Applied to the core data of
`space_coarse_core_data` for `p`, `q` and `p ≫ q` this gives the degree clauses of
`space_coarse_data_tuple`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
open HodgeAtoms.Stack.IntegralSubstack

attribute [local instance] Stacks.AlgebraicGeometry.Space.pointTopology

namespace HodgeAtoms.Stack

universe u

/-- For a dominant morphism `g : A ⟶ B` of integral schemes, the degree of the function field of
`A` over that of `B` (through the function field map of `g`) is the residue degree of `g` at the
generic point of `A`. -/
private theorem finrank_functionFieldMap_eq_residueDegree {A B : Scheme.{u}} [AlgebraicGeometry.IsIntegral A]
    [AlgebraicGeometry.IsIntegral B] (g : A ⟶ B) [IsDominant g] :
    (letI : Algebra B.functionField A.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra;
      Module.finrank B.functionField A.functionField) = g.residueDegree (genericPoint A) := by
  letI : Algebra B.functionField A.functionField :=
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra
  rw [← g.finrank_fieldRange_functionFieldMap_eq_residueDegree]
  refine Algebra.finrank_eq_of_equiv_equiv
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.rangeRestrictFieldEquiv
    (RingEquiv.refl A.functionField) ?_
  ext x
  exact RingHom.rangeRestrictFieldEquiv_apply_coe _ x

/-- Integral closed image and dimension drop along one coarse morphism: see the file
docstring. -/
@[blueprint "def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_coarse_degree_one"]
theorem spaceCoarseDegreeOne {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))} {p : StackOver.Hom X Y}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (k : ℤ)
    (D : Stacks.AlgebraicGeometry.Space.BaseSpaceDimensionSituation.{u})
    (hDbase : D.base = Spec (CommRingCat.of K))
    {X' Y' : (Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem)ᵒᵖ ⥤ Type u}
    (sX' : X' ⟶ D.space) (sY' : Y' ⟶ D.space) (hX' : D.IsGood sX') (hY' : D.IsGood sY')
    (f : X' ⟶ Y') (hfB : f ≫ sY' = sX')
    (MX MY : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj
      (Spec (CommRingCat.of K))))
    (πX : StackOver.Hom X (StackOver.ofAlgSpace MX))
    (πY : StackOver.Hom Y (StackOver.ofAlgSpace MY))
    (hπX : coarseModuliSpaceDMStack X hX.1 hX.2.1 hX.2.2 MX.left πX.left)
    (hπY : coarseModuliSpaceDMStack Y hY.1 hY.2.1 hY.2.2 MY.left πY.left)
    (qMX : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MX.left ⟶
      yoneda.obj D.base)
    (qMY : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MY.left ⟶
      yoneda.obj D.base)
    (hqMX : qMX ≫ yoneda.map (eqToHom hDbase) = MX.hom.hom)
    (hqMY : qMY ≫ yoneda.map (eqToHom hDbase) = MY.hom.hom)
    (fM : MX.left ⟶ MY.left)
    (hfMbase : fM.hom ≫ qMY = qMX)
    (hcompatM : Nonempty (Pseudofunctor.StrongTrans.Modification
      (πX.left.vcomp (ofPresheafHom fM.hom)) (p.left.vcomp πY.left)))
    (αX : (StacksBridge.spaceRestriction D.site D.base D.base_mem
      (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MX.left) qMX).toFunctor ≅ X')
    (αY : (StacksBridge.spaceRestriction D.site D.base D.base_mem
      (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MY.left) qMY).toFunctor ≅ Y')
    (hαf : αX.hom ≫ f =
      StacksBridge.spaceRestrictionMap fM.hom hfMbase ≫ αY.hom)
    (ιX : {W : IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} ≃
      {Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem X' //
        Stacks.AlgebraicGeometry.Space.deltaDimension D sX' Z = k})
    (ιY : {W : IntegralClosedSubstack Y //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} ≃
      {Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem Y' //
        Stacks.AlgebraicGeometry.Space.deltaDimension D sY' Z = k})
    (eX : @Homeomorph _ _ (dmFiniteTypeProperStacks.pointsTopology X.X)
      (Stacks.AlgebraicGeometry.Space.pointTopology D.site D.base D.base_mem X'))
    (eY : @Homeomorph _ _ (dmFiniteTypeProperStacks.pointsTopology Y.X)
      (Stacks.AlgebraicGeometry.Space.pointTopology D.site D.base D.base_mem Y'))
    (hcomm : ∀ x : dmFiniteTypeProperStacks.points X.X,
        Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X' f (eX x) =
          eY (HodgeAtoms.Stack.stackPointsMap p.left x))
    (hιX : ∀ (w : {W : IntegralClosedSubstack X //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}),
        Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base D.base_mem X' (ιX w).1.subspace =
          closure (⇑eX '' Set.range
            (HodgeAtoms.Stack.stackPointsMap (w.1.W.inclusionOver X).left)))
    (hιY : ∀ (w : {W : IntegralClosedSubstack Y //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}),
        Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base D.base_mem Y' (ιY w).1.subspace =
          closure (⇑eY '' Set.range
            (HodgeAtoms.Stack.stackPointsMap (w.1.W.inclusionOver Y).left)))
    (mX : {W : IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} → ℚ)
    (hmXspec : ∀ w : {W : IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
      isCoarseImageWeight (MX := MX) (πX := πX) (qMX := qMX) (αX := αX)
        D hDbase hqMX sX' hX' w.1 (mX w))
    (mY : {W : IntegralClosedSubstack Y //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} → ℚ)
    (hmYspec : ∀ w : {W : IntegralClosedSubstack Y //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
      isCoarseImageWeight (MX := MY) (πX := πY) (qMX := qMY) (αX := αY)
        D hDbase hqMY sY' hY' w.1 (mY w))
    (repX : ∀ (κ : Type u) [Field κ]
        (hκ : D.site.Contains (Spec (CommRingCat.of κ)))
        (hκspec : IsSpecOfField (Spec (CommRingCat.of κ)))
        (x : X.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of κ))⟩),
      eX (StackPoints.mk ⟨Spec (CommRingCat.of κ), hκspec, x⟩) =
        Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem
          (StacksBridge.spaceRestriction D.site D.base D.base_mem
            (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MX.left) qMX).toFunctor
          αX.hom
          (Stacks.AlgebraicGeometry.Space.FieldValuedPoint.«class» D.site D.base D.base_mem
            (StacksBridge.spaceRestriction D.site D.base D.base_mem
              (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MX.left) qMX).toFunctor
            ⟨κ, hκ,
              qMX.app _
                (pt MX.left.obj ((πX.left.app ⟨op (Spec (CommRingCat.of κ))⟩).toFunctor.obj x)),
              ⟨pt MX.left.obj ((πX.left.app ⟨op (Spec (CommRingCat.of κ))⟩).toFunctor.obj x),
                (StacksBridge.mem_spaceRestriction_iff D.site D.base D.base_mem
                  (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MX.left) qMX _ _).2
                  rfl⟩⟩))
    (repY : ∀ (κ : Type u) [Field κ]
        (hκ : D.site.Contains (Spec (CommRingCat.of κ)))
        (hκspec : IsSpecOfField (Spec (CommRingCat.of κ)))
        (y : Y.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of κ))⟩),
      eY (StackPoints.mk ⟨Spec (CommRingCat.of κ), hκspec, y⟩) =
        Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem
          (StacksBridge.spaceRestriction D.site D.base D.base_mem
            (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MY.left) qMY).toFunctor
          αY.hom
          (Stacks.AlgebraicGeometry.Space.FieldValuedPoint.«class» D.site D.base D.base_mem
            (StacksBridge.spaceRestriction D.site D.base D.base_mem
              (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MY.left) qMY).toFunctor
            ⟨κ, hκ,
              qMY.app _
                (pt MY.left.obj ((πY.left.app ⟨op (Spec (CommRingCat.of κ))⟩).toFunctor.obj y)),
              ⟨pt MY.left.obj ((πY.left.app ⟨op (Spec (CommRingCat.of κ))⟩).toFunctor.obj y),
                (StacksBridge.mem_spaceRestriction_iff D.site D.base D.base_mem
                  (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MY.left) qMY _ _).2
                  rfl⟩⟩))
    (hJac : Stacks.AlgebraicGeometry.Space.HasEtaleLocalProperty D.site D.base D.base_mem D.space
      (fun T : Scheme.{u} => JacobsonSpace T))
    (hδ0 : ∀ b : Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem D.space,
      IsClosed ({b} : Set (Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem D.space)) →
        D.delta b = 0) :
(∀ (w : {W : IntegralClosedSubstack X //
            W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
          (V : IntegralClosedSubstack Y)
          (r : StackOver.Hom (w.1.W.toStackOver X) (V.W.toStackOver Y)) (d : ℕ),
        IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties X w.1)
            (closedSubstack_inherits_stack_properties Y V) r →
        Nonempty (((show w.1.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
              r.left) ≫
            (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
              (V.W.inclusionOver Y).left)) ≅
          (show w.1.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
            (w.1.W.inclusionOver X).left) ≫
            (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left)) →
        HasCoarseDegree w.1 V r d →
        ∀ hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k,
          (mX w * (Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage D sX' sY'
            hX' hY' f (ιX w).1 : ℚ)) = (d : ℚ) * mY ⟨V, hV⟩) := by
  intro w V r d _hProper hsq hcd hV
  -- The two weights, unpacked once each.
  obtain ⟨-, jX, -, hjXmod, hGoodX, ZW, hZW, hmX⟩ :=
    (isCoarseImageWeight_iff D hDbase hqMX sX' hX' w.1 (mX w)).1 (hmXspec w)
  obtain ⟨-, jY, -, hjYmod, hGoodY, ZV, hZV, hmY⟩ :=
    (isCoarseImageWeight_iff D hDbase hqMY sY' hY' V (mY ⟨V, hV⟩)).1 (hmYspec ⟨V, hV⟩)
  -- The coarse degree, unpacked once.
  obtain ⟨A, B, g, hAint, hBint, hgdom, ft, jA, jB, -, hftmod, hAaff, -, hBaff, -,
    hjA, hdA, hjB, -, hg, hfin⟩ := hcd
  have := hAint
  have := hBint
  have := hgdom
  have := hAaff
  have := hBaff
  -- The charts lie in the site.
  have hbase : D.site.Contains (Spec (CommRingCat.of K)) := hDbase ▸ D.base_mem
  have hsiteA : D.site.Contains A := by
    have := coarseOpenChart_locallyOfFiniteType X w.1 hjA
    exact lt_of_le_of_lt (Stacks.AlgebraicGeometry.Scheme.size_le_of_locallyOfFiniteType
      (yoneda.preimage (jA ≫ (selectedCoarseDenseAffineOpen X w.1).1.hom.hom))) hbase
  have hsiteB : D.site.Contains B := by
    have := coarseOpenChart_locallyOfFiniteType Y V hjB
    exact lt_of_le_of_lt (Stacks.AlgebraicGeometry.Scheme.size_le_of_locallyOfFiniteType
      (yoneda.preimage (jB ≫ (selectedCoarseDenseAffineOpen Y V).1.hom.hom))) hbase
  -- The square of selected coarse spaces commutes.
  have hSqAlg : ft.left ≫ jY = jX ≫ fM :=
    selectedCoarseAmbientSquare (selectedCoarseDenseAffineOpen X w.1).2.1.left
      (selectedCoarseDenseAffineOpen Y V).2.1.left πX.left πY.left
      (w.1.W.inclusionOver X).left (V.W.inclusionOver Y).left r.left p.left
      ft.left jX jY fM (selectedCoarseDenseAffineOpen X w.1).2.2.2.2.2.2.2.1.1
      hftmod hjXmod hjYmod hcompatM ⟨hsq.some.inv.as⟩
  have hSqPre : ft.left.hom ≫ jY.hom = jX.hom ≫ fM.hom := by
    have := congrArg (fun φ => φ.hom) hSqAlg
    simpa using this
  obtain ⟨htop, hSq⟩ := spaceRestrictionSquare (B := D.site) (S := D.base) (hS := D.base_mem)
    hSqPre hfMbase hαf
  -- The top arrow: generic point and degree.
  obtain ⟨hξη, hdegT⟩ := restrictionChartGenericDegree ft.left.hom htop
    ((StacksBridge.spaceRestrictionMap jX.hom rfl ≫ αX.hom) ≫ sX')
    ((StacksBridge.spaceRestrictionMap jY.hom rfl ≫ αY.hom) ≫ sY')
    hGoodX hGoodY ZW ZV hZW hZV hsiteA hsiteB jA jB hjA hjB g hg
  -- The left arrow: generic point.
  have hξζ := weightInclusionGenericPoint D sX' hX' πX qMX αX eX repX w.1 (ιX w).1 (hιX w)
    jX hjXmod ZW hZW hsiteA jA hjA hdA
  have hsquare := degreeOverImage_square
    ((StacksBridge.spaceRestrictionMap jX.hom rfl ≫ αX.hom) ≫ sX')
    ((StacksBridge.spaceRestrictionMap jY.hom rfl ≫ αY.hom) ≫ sY') sX' sY'
    hGoodX hGoodY hX' hY' (StacksBridge.spaceRestrictionMap ft.left.hom htop)
    (StacksBridge.spaceRestrictionMap jX.hom rfl ≫ αX.hom)
    (StacksBridge.spaceRestrictionMap jY.hom rfl ≫ αY.hom) f hSq ZW ZV (ιX w).1
    rfl rfl rfl hξη hξζ
  have hdeg : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage D
      ((StacksBridge.spaceRestrictionMap jX.hom rfl ≫ αX.hom) ≫ sX')
      ((StacksBridge.spaceRestrictionMap jY.hom rfl ≫ αY.hom) ≫ sY') hGoodX hGoodY
      (StacksBridge.spaceRestrictionMap ft.left.hom htop) ZW = d := by
    rw [hdegT, ← finrank_functionFieldMap_eq_residueDegree g]
    exact hfin
  rw [hdeg] at hsquare
  rw [hmX, hmY]
  exact_mod_cast hsquare

end HodgeAtoms.Stack
