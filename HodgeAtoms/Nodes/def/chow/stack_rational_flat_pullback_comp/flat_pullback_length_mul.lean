module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.scheme_flat_stalk_length_mul
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.two_fibre_product_pullback_etale_surj
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.closed_substack_etale_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.pullback_atlas_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_atlas_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.atlas_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_length_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.components_dominate
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_base_change_locally_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import Mathlib.AlgebraicGeometry.PullbackCarrier
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import Mathlib.Algebra.Category.Ring.Topology
import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Topology.ContinuousMap.Ordered
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.RingTheory.Nagata

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Multiplicativity of generic flat-pullback Artinian lengths under composition:
for separated finite-type Deligne–Mumford stacks over a locally Noetherian scheme,
with `f` flat of pure relative dimension and `g` arbitrary. -/
@[blueprint "stack_rational_flat_pullback_comp.flat_pullback_length_mul"]
theorem flat_pullback_length_mul
    {S : Scheme.{u}} [IsLocallyNoetherian S] {X Y Z : StackOver S}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y) (hZ : IsSeparatedDMFiniteType Z)
    (f : StackOver.Hom X Y) (g : StackOver.Hom Y Z)
    (hf : IsFlatMorphismDMStacks f.left)
    (r : ℕ) (hfd : IsPureRelativeDimensionDMStacks f.left r)
    (V : IntegralClosedSubstack Z) (U : IntegralClosedSubstack Y) (W : IntegralClosedSubstack X)
    (hU : IsInverseImageComponent g V U) (hW : IsInverseImageComponent f U W)
    (hWfg : IsInverseImageComponent
      (Over.homMk (f.left ≫ g.left) (by rw [Category.assoc, Over.w g, Over.w f]) : StackOver.Hom X Z)
      V W)
    (m_g m_f m_fg : ℚ)
    (hmg : HasFlatPullbackLength g V U m_g)
    (hmf : HasFlatPullbackLength f U W m_f)
    (hmfg : HasFlatPullbackLength
      (Over.homMk (f.left ≫ g.left) (by rw [Category.assoc, Over.w g, Over.w f]) : StackOver.Hom X Z)
      V W m_fg) :
    m_fg = m_g * m_f := by
  classical
  let fg : StackOver.Hom X Z :=
    Over.homMk (f.left ≫ g.left) (by rw [Category.assoc, Over.w g, Over.w f])
  -- Step 1: Build atlases B → Y ×_Z V and A → X ×_Y h_B and iterated atlas p : h_A → X ×_Z V.
  obtain ⟨B, hB, q, hqE, hqS⟩ := inverse_image_atlas_exists hY hZ g V U hU
  let qY : (schemeStack B).toSchPseudofunctor.StrongTrans Y.X.toSchPseudofunctor :=
    q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left (V.W.inclusionOver Z).left)
  obtain ⟨A, r_A, hrAE, hrAS⟩ := (hfd B qY).1
  let π : A ⟶ B := yoneda.preimage (homOfStrongTrans (X := yoneda.obj A) (Y := yoneda.obj B)
    (r_A.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left qY)))
  have hπFlat : Flat π := hf B qY A r_A hrAE hrAS
  have hπLFT : LocallyOfFiniteType π := by
    have hX_lft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack X := by
      rcases hX.2.2 with ⟨hAlg, A₀, _, hlft⟩
      exact ⟨hAlg, A₀, hlft⟩
    let WT : StackOver B :=
      ⟨twoFibreProductStack f.left qY, TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left qY⟩
    have hWT_lft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack WT :=
      stackBaseChange_locallyOfFiniteType f hX_lft hY.1.isAlgebraicStack qY
    let AA : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left qY) :=
      { U := A
        map := r_A
        isSmooth := ⟨hrAE.1, hrAE.2.1, fun S s₀ => by
          obtain ⟨R, σ, hσ⟩ := hrAE.2.2 S s₀
          have : Etale (yoneda.preimage (σ.a ≫ R.toBase)) := hσ
          exact ⟨R, σ, inferInstance⟩⟩
        isSurjective := hrAS }
    have hstr_lft : LocallyOfFiniteType (WT.str ((r_A.app (.mk (op A))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A ⟶ A)) from ⟨⟨𝟙 A⟩⟩))) :=
      ((finite_type_atlas_criterion WT hWT_lft.1).1.mpr hWT_lft) AA
    have hstr_eq : WT.str ((r_A.app (.mk (op A))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A ⟶ A)) from ⟨⟨𝟙 A⟩⟩)) = π := by
      let φ : yoneda.obj A ⟶ yoneda.obj B := homOfStrongTrans (X := yoneda.obj A)
        (Y := yoneda.obj B) (r_A.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left qY))
      have h := congrArg (fun ψ : yoneda.obj A ⟶ yoneda.obj B => ψ.app (op A) (𝟙 A))
        (yoneda.map_preimage φ)
      change φ.app (op A) (𝟙 A) = yoneda.preimage φ
      rw [← h]
      exact Category.id_comp (yoneda.preimage φ)
    rwa [← hstr_eq]
  have hA : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨p, hpE, hpS, ⟨eFst⟩, _⟩ :=
    twoFibreProduct_iterated_etale_atlas (W := V.W.toStack) f.left g.left
      (V.W.inclusionOver Z).left q hqE hqS r_A hrAE hrAS
  -- Step 2: Generic point a ∈ genericPoints A over the generic point of W, giving m_fg.
  obtain ⟨a, ha_gen, T, tW, xT, hxT_gen, hxT_eq⟩ :=
    atlas_generic_point hX hZ fg V W hWfg A p hpE hpS
  have ha_imgW : IsSubstackGenericPointImage X.X W.W
      (dmFiniteTypeProperStacks.pointOfScheme X.X A
        (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fg.left (V.W.inclusionOver Z).left)) a) :=
    ⟨T, tW, xT, hxT_gen, hxT_eq⟩
  have hm_fg_eq : m_fg = ((@SchemeFundamentalCyclePreparation.genericComponentLengthCycle A hA) a : ℚ) :=
    inverse_image_length_unique fg V W hmfg
      ((HasFlatPullbackLength_iff fg V W _).mpr
        ⟨hWfg, A, hA, p, hpE, hpS, a, ha_gen, ha_imgW, rfl⟩)
  -- Step 3: Show b := π a maps under qY to a generic point image of U.
  have hpt_ofScheme : ∀ {G : StackInGroupoids.{u}} {S : Scheme.{u}}
      (m : (schemeStack S).toSchPseudofunctor.StrongTrans G.toSchPseudofunctor) (s : S),
      dmFiniteTypeProperStacks.pointOfScheme G S m s =
      (show dmFiniteTypeProperStacks.points G from
        Quot.mk _ ⟨Spec (S.residueField s), ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (m.app (.mk (op (Spec (S.residueField s))))).toFunctor.obj ⟨⟨S.fromSpecResidueField s⟩⟩⟩) := by
    intro G S m s
    refine Quot.sound ⟨Spec (S.residueField s),
      ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (G.toSchPseudofunctor.mapId _)).app _ ≪≫
      (Cat.Hom.toNatIso (m.naturality (S.fromSpecResidueField s).op.toLoc)).symm.app ⟨⟨𝟙 S⟩⟩ ≪≫
      (Cat.Hom.toNatIso (G.toSchPseudofunctor.mapId _)).symm.app _
  let b : B := π.base a
  have hp_eq_rA :
      dmFiniteTypeProperStacks.pointOfScheme X.X A
        (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fg.left (V.W.inclusionOver Z).left)) a =
      dmFiniteTypeProperStacks.pointOfScheme X.X A
        (r_A.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left qY)) a := by
    rw [hpt_ofScheme, hpt_ofScheme]
    refine Quot.sound ⟨Spec (A.residueField a),
      ⟨A.residueField a, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    let eApp : ((p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fg.left (V.W.inclusionOver Z).left)).app
        (.mk (op (Spec (A.residueField a))))).toFunctor.obj ⟨⟨A.fromSpecResidueField a⟩⟩ ≅
        ((r_A.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left qY)).app
        (.mk (op (Spec (A.residueField a))))).toFunctor.obj ⟨⟨A.fromSpecResidueField a⟩⟩ :=
      { hom := (eFst.hom.as.app (.mk (op (Spec (A.residueField a))))).toNatTrans.app
          ⟨⟨A.fromSpecResidueField a⟩⟩
        inv := (eFst.inv.as.app (.mk (op (Spec (A.residueField a))))).toNatTrans.app
          ⟨⟨A.fromSpecResidueField a⟩⟩
        hom_inv_id := by
          have h := congrArg (fun τ => (τ.as.app (.mk (op (Spec (A.residueField a))))).toNatTrans.app
            ⟨⟨A.fromSpecResidueField a⟩⟩) eFst.hom_inv_id
          exact h
        inv_hom_id := by
          have h := congrArg (fun τ => (τ.as.app (.mk (op (Spec (A.residueField a))))).toNatTrans.app
            ⟨⟨A.fromSpecResidueField a⟩⟩) eFst.inv_hom_id
          exact h }
    exact (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId (.mk (op (Spec (A.residueField a)))))).app _ ≪≫
      eApp ≪≫
      (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId (.mk (op (Spec (A.residueField a)))))).symm.app _
  have hf_rA_eq_qYb :
      dmFiniteTypeProperStacks.pointOfScheme Y.X A
        ((r_A.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left qY)).vcomp f.left) a =
      dmFiniteTypeProperStacks.pointOfScheme Y.X B qY b := by
    rw [hpt_ofScheme, hpt_ofScheme]
    let ka := A.residueField a
    let kb := B.residueField b
    let φres : Spec ka ⟶ Spec kb := Spec.map (π.residueFieldMap a)
    have hcomm : φres ≫ B.fromSpecResidueField b = A.fromSpecResidueField a ≫ π :=
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField π a
    let objA := (r_A.app (.mk (op (Spec ka)))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (Spec ka ⟶ A)) from ⟨⟨A.fromSpecResidueField a⟩⟩)
    have hobjA_snd : objA.snd =
        (show ULift.{u + 1} (Discrete (Spec ka ⟶ B)) from ⟨⟨A.fromSpecResidueField a ≫ π⟩⟩) := by
      have h := congrArg (fun τ : yoneda.obj A ⟶ yoneda.obj B =>
          τ.app (op (Spec ka)) (A.fromSpecResidueField a))
        (yoneda.map_preimage (homOfStrongTrans (X := yoneda.obj A) (Y := yoneda.obj B)
          (r_A.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left qY))))
      change A.fromSpecResidueField a ≫ π = pt (yoneda.obj B) objA.snd at h
      rcases hs : objA.snd with ⟨⟨m⟩⟩
      rw [hs] at h
      exact ULift.ext (Discrete.ext h.symm)
    refine Quot.sound ⟨Spec ka, ⟨ka, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, φres, ⟨?_⟩⟩
    refine (Cat.Hom.toNatIso (Y.X.toSchPseudofunctor.mapId (.mk (op (Spec ka))))).app _ ≪≫ ?_
    refine objA.iso ≪≫ (qY.app (.mk (op (Spec ka)))).toFunctor.mapIso (eqToIso hobjA_snd) ≪≫ ?_
    refine (qY.app (.mk (op (Spec ka)))).toFunctor.mapIso
      (eqToIso (show (show ULift.{u + 1} (Discrete (Spec ka ⟶ B)) from
          ⟨⟨A.fromSpecResidueField a ≫ π⟩⟩) =
        ((schemeStack B).toSchPseudofunctor.map φres.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (Spec kb ⟶ B)) from ⟨⟨B.fromSpecResidueField b⟩⟩) from by
        change ULift.up (Discrete.mk (A.fromSpecResidueField a ≫ π)) =
          ULift.up (Discrete.mk (φres ≫ B.fromSpecResidueField b))
        rw [hcomm])) ≪≫ ?_
    exact (Cat.Hom.toNatIso (qY.naturality φres.op.toLoc)).app _
  have hb_imgU : IsSubstackGenericPointImage Y.X U.W
      (dmFiniteTypeProperStacks.pointOfScheme Y.X B qY b) := by
    let : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
      dmFiniteTypeProperStacks.pointsTopology X.X
    let : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
      dmFiniteTypeProperStacks.pointsTopology Y.X
    let : TopologicalSpace (dmFiniteTypeProperStacks.points U.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology U.W.toStack
    let : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    let f_WU : StackInGroupoids.Hom W.W.toStack U.W.toStack :=
      U.W.lift ((W.W.inclusionOver X).left.vcomp f.left)
        (fun T w => (isContainedInInverseImage_iff f.left U.W W.W).mp hW.1 T w.obj w.property)
    let tU : StackInGroupoids.Hom (schemeStack T) U.W.toStack := tW.vcomp f_WU
    obtain ⟨fbar, hfbar_cont, hfbar_mk⟩ := exists_continuous_points_map_mk (X := X.X) (Y := Y.X) f.left
    obtain ⟨fWU_pts, hfWU_cont, hfWU_mk⟩ :=
      exists_continuous_points_map_mk (X := W.W.toStack) (Y := U.W.toStack) f_WU
    obtain ⟨ιU, hιU_emb, hιU_mk⟩ := U.W.exists_isClosedEmbedding_points
    have hpt_tU : dmFiniteTypeProperStacks.pointOfScheme Y.X T
        (tU.vcomp (U.W.inclusionOver Y).left) xT =
        dmFiniteTypeProperStacks.pointOfScheme Y.X B qY b := by
      have h1 : dmFiniteTypeProperStacks.pointOfScheme Y.X T
          (tU.vcomp (U.W.inclusionOver Y).left) xT =
          fbar (dmFiniteTypeProperStacks.pointOfScheme X.X T (tW.vcomp (W.W.inclusionOver X).left) xT) := by
        rw [hpt_ofScheme, hpt_ofScheme]
        let kT := T.residueField xT
        let cT : (schemeStack T).toSchPseudofunctor.obj (.mk (op (Spec kT))) :=
          ⟨⟨T.fromSpecResidueField xT⟩⟩
        have hmk := hfbar_mk ⟨Spec kT, ⟨kT, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          ((tW.vcomp (W.W.inclusionOver X).left).app (.mk (op (Spec kT)))).toFunctor.obj cT⟩
        exact hmk.symm
      have h2 : fbar (dmFiniteTypeProperStacks.pointOfScheme X.X A
          (r_A.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left qY)) a) =
          dmFiniteTypeProperStacks.pointOfScheme Y.X A
            ((r_A.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left qY)).vcomp f.left) a := by
        rw [hpt_ofScheme, hpt_ofScheme]
        let ka := A.residueField a
        exact hfbar_mk ⟨Spec ka, ⟨ka, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (((r_A.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left qY)).app
            (.mk (op (Spec ka)))).toFunctor.obj ⟨⟨A.fromSpecResidueField a⟩⟩)⟩
      rw [h1, hxT_eq, hp_eq_rA, h2, hf_rA_eq_qYb]
    refine ⟨T, tU, xT, ?_, hpt_tU⟩
    let ptW := dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T tW xT
    let ptU := dmFiniteTypeProperStacks.pointOfScheme U.W.toStack T tU xT
    have hfWU_ptW : fWU_pts ptW = ptU := by
      dsimp only [ptW, ptU]
      rw [hpt_ofScheme, hpt_ofScheme]
      let kT := T.residueField xT
      exact hfWU_mk ⟨Spec kT, ⟨kT, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (tW.app (.mk (op (Spec kT)))).toFunctor.obj ⟨⟨T.fromSpecResidueField xT⟩⟩⟩
    let C : Set (dmFiniteTypeProperStacks.points U.W.toStack) := closure {ptU}
    let CY : Set (dmFiniteTypeProperStacks.points Y.X) := ιU '' C
    have hC_closed : IsClosed C := isClosed_closure
    have hC_irr : IsIrreducible C := isIrreducible_singleton.closure
    have hCY_closed : IsClosed CY := hιU_emb.isClosedMap C hC_closed
    have hCY_irr : IsIrreducible CY := hC_irr.image ιU hιU_emb.continuous.continuousOn
    obtain ⟨KU, hKU⟩ :=
      exists_integralClosedSubstack_of_isClosed_of_isIrreducible Y hY CY hCY_closed hCY_irr
    have hKU_le_U : KU.W ≤ U.W := by
      intro S x hx
      refine IntegralClosedSubstack.map_mem_of_fieldPoints KU (KU.W.inclusionOver Y).left U.W
        (fun a' => ?_) S ⟨x, hx⟩
      have ha'_CY : (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a'.S, a'.isSpecOfField, a'.x.obj⟩) ∈ CY :=
        (hKU ⟨a'.S, a'.isSpecOfField, a'.x.obj⟩).mp a'.x.property
      rcases ha'_CY with ⟨u, -, hu_eq⟩
      induction u using Quot.ind with
      | _ u =>
      rcases u with ⟨Su, hSu, xu⟩
      have hιu := hιU_mk ⟨Su, hSu, xu⟩
      exact U.W.mem_of_points_eq ⟨a'.S, a'.isSpecOfField, a'.x.obj⟩
        ⟨Su, hSu, xu.obj⟩ (hu_eq.symm.trans hιu) xu.property
    have hW_in_KU : IsContainedInInverseImage f.left KU.W W.W := by
      apply (isContainedInInverseImage_iff f.left KU.W W.W).mpr
      intro S w hw
      refine IntegralClosedSubstack.map_mem_of_fieldPoints W ((W.W.inclusionOver X).left.vcomp f.left)
        KU.W (fun a' => ?_) S ⟨w, hw⟩
      apply (hKU ⟨a'.S, a'.isSpecOfField,
        (((W.W.inclusionOver X).left.vcomp f.left).app ⟨op a'.S⟩).toFunctor.obj a'.x⟩).mpr
      have ha'_cl : (show dmFiniteTypeProperStacks.points W.W.toStack from
          Quot.mk _ ⟨a'.S, a'.isSpecOfField, a'.x⟩) ∈ closure ({ptW} : Set _) := by
        change _ ∈ closure {dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T tW xT}
        rw [hxT_gen]; trivial
      have h_in_C : fWU_pts (Quot.mk _ ⟨a'.S, a'.isSpecOfField, a'.x⟩) ∈ C := by
        have h1 := image_closure_subset_closure_image hfWU_cont
          (Set.mem_image_of_mem fWU_pts ha'_cl)
        simpa [C, Set.image_singleton, hfWU_ptW] using h1
      refine ⟨fWU_pts (Quot.mk _ ⟨a'.S, a'.isSpecOfField, a'.x⟩), h_in_C, ?_⟩
      rw [hfWU_mk a']
      exact hιU_mk ⟨a'.S, a'.isSpecOfField, (f_WU.app ⟨op a'.S⟩).toFunctor.obj a'.x⟩
    have hU_le_KU : U.W ≤ KU.W :=
      (flat_components_dominate hX hY f hf U W hW KU.W hKU_le_U).resolve_right (not_not.mpr hW_in_KU)
    change closure ({ptU} : Set _) = Set.univ
    ext u
    simp only [Set.mem_univ, iff_true]
    induction u using Quot.ind with
    | _ u =>
    rcases u with ⟨Su, hSu, xu⟩
    have hxu_KU : KU.W.objects.prop ⟨op Su⟩ xu.obj := hU_le_KU ⟨op Su⟩ xu.obj xu.property
    have hmem_CY : ιU (Quot.mk _ ⟨Su, hSu, xu⟩) ∈ CY := by
      rw [hιU_mk ⟨Su, hSu, xu⟩]
      exact (hKU ⟨Su, hSu, xu.obj⟩).mp hxu_KU
    rcases hmem_CY with ⟨u', hu'_C, hu'_eq⟩
    exact (hιU_emb.injective hu'_eq) ▸ hu'_C
  -- Step 4: Pull back U.W along qY to get reduced closed subscheme i : B_U ⟶ B and lift b₀ : B_U.
  obtain ⟨B_U, i, hi_closed, hBU_red, q_U, hqUE, hqUS, hqU_eq, _hpullback, hlift_b⟩ :=
    closed_substack_etale_pullback g V U hU.1 B q hqE hqS
  obtain ⟨b₀, hi_b₀⟩ := hlift_b b hb_imgU
  -- Step 5: Pick c ∈ A ×_B B_U over (a, b₀) and apply scheme_flat_stalk_length_mul.
  obtain ⟨c, hc_fst, hc_snd⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := π) (g := i) a b₀ hi_b₀.symm
  obtain ⟨hb_gen, hc_gen, hAU_noeth, hlen_mul⟩ :=
    scheme_flat_stalk_length_mul π i a ha_gen b₀ hi_b₀ c hc_fst hc_snd
  have hm_g_eq : m_g = ((@SchemeFundamentalCyclePreparation.genericComponentLengthCycle B hB) b : ℚ) :=
    inverse_image_length_unique g V U hmg
      ((HasFlatPullbackLength_iff g V U _).mpr ⟨hU, B, hB, q, hqE, hqS, b, hb_gen, hb_imgU, rfl⟩)
  -- Step 6: Build étale surjective p_U : h_{A_U} ⟶ X ×_Y U over c, giving m_f.
  obtain ⟨p_U, hpUE, hpUS, hpU_pt_all⟩ :=
    pullback_atlas_base_change f.left (U.W.inclusionOver Y).left qY r_A hrAE hrAS i q_U hqUE hqUS hqU_eq
  have hpU_pt :
      dmFiniteTypeProperStacks.pointOfScheme X.X (Limits.pullback π i : Scheme.{u})
        (p_U.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left (U.W.inclusionOver Y).left)) c =
      dmFiniteTypeProperStacks.pointOfScheme X.X A
        (r_A.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left qY)) a :=
    (hpU_pt_all c).trans (congrArg
      (dmFiniteTypeProperStacks.pointOfScheme X.X A
        (r_A.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left qY))) hc_fst)
  have hc_imgW : IsSubstackGenericPointImage X.X W.W
      (dmFiniteTypeProperStacks.pointOfScheme X.X (Limits.pullback π i : Scheme.{u})
        (p_U.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left (U.W.inclusionOver Y).left)) c) := by
    rw [hpU_pt, ← hp_eq_rA]
    exact ha_imgW
  have hm_f_eq : m_f =
      ((@SchemeFundamentalCyclePreparation.genericComponentLengthCycle
        (Limits.pullback π i : Scheme.{u}) hAU_noeth) c : ℚ) :=
    inverse_image_length_unique f U W hmf
      ((HasFlatPullbackLength_iff f U W _).mpr
        ⟨hW, (Limits.pullback π i : Scheme.{u}), hAU_noeth, p_U, hpUE, hpUS, c, hc_gen, hc_imgW, rfl⟩)
  rw [hm_fg_eq, hm_g_eq, hm_f_eq, hlen_mul]

end HodgeAtoms.Stack
