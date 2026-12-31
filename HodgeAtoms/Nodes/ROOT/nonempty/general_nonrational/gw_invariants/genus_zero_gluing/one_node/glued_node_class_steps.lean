module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_carries
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_point_etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_ambient
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.prestable_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.piece_product_theory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_first
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_ambient_curves_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class.intro.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.refined_gysin_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.flat_base_change_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_diagonal_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.etale_base_change
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.inverse_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».chow.refined_gysin_first_chern
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».qrr_flow.grr.smoothing_ambient
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The map from the matched stack to `X` given by `x` on `P`. -/
local notation "matched(" test "," ι "," x "," X ")" =>
  ((show (StackOver.twoFibreProduct test ι).toOver ⟶ StackOver.toOver X from
    StackOver.twoFibreProductFst test ι ≫ x) : StackOver.Hom (StackOver.twoFibreProduct test ι) X)
/-- The universal prestable curve of the theory `T`, over the complex numbers. -/
local notation "curves(" T ")" => (StackOver.mk (PrestableTheory.C T)
  (Pseudofunctor.StrongTrans.vcomp (PrestableTheory.q T) (StableMapRelativePOTData.b (PrestableTheory.theory T))) :
    StackOver (Spec (.of ℂ)))
/-- The curve over the stable maps, over the complex numbers. -/
local notation "curve(" U "," X ")" => (StackOver.mk (StableMapMarkedCotangentPresentation.U U)
  (Pseudofunctor.StrongTrans.vcomp (StableMapMarkedCotangentPresentation.π U) (StackOver.toBase X)) :
    StackOver (Spec (.of ℂ)))
/-- The node of the curves glued over `D`, as a map to the universal prestable curve. -/
local notation "node(" N "," γ "," T ")" => Pseudofunctor.StrongTrans.vcomp
  (Pseudofunctor.StrongTrans.vcomp (OneNodeFamily.s N) (OneNodeFamily.l N))
  (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (Over.Hom.left γ) (PrestableTheory.q T))

/-- The class of `Q` in terms of the class of the stable maps, with the degrees put together. -/
theorem nodeClass_eq_of_steps {M C S N Q : StackOver (Spec (CommRingCat.of ℂ))}
    (hM : IsSeparatedDMFiniteType M) (hC : IsSeparatedDMFiniteType C) (hS : IsSeparatedDMFiniteType S)
    (hN : IsSeparatedDMFiniteType N) (hQ : IsSeparatedDMFiniteType Q) (π : StackOver.Hom C M)
    (flat : IsFlatMorphismDMStacks π.left) (one : IsPureRelativeDimensionDMStacks π.left 1)
    (x : StackOver.Hom C S) (i : StackOver.Hom N S)
    (hi : IsStackRegularClosedImmersionOfCodimension 2 i.left)
    (u : StackOver.Hom Q (StackOver.twoFibreProduct x i)) (flat' : IsFlatMorphismDMStacks u.left)
    (zero : IsPureRelativeDimensionDMStacks u.left 0) {a d b f m : ℤ}
    (w : rationalChowGroup M.X a) (v : rationalChowGroup M.X d) (wC : rationalChowGroup C.X b)
    (wQ : rationalChowGroup Q.X f) (h₁ : a = d) (h₂ : a + ((1 : ℕ) : ℤ) = b)
    (h₃ : b - ((2 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = f) (h₄ : f = m)
    (h₅ : d + ((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = m) (e₁ : v = rationalChowReindex h₁ w)
    (e₂ : rationalChowReindex h₂ (rationalChowFlatPullback hC hM π flat 1 one a w) = wC)
    (e₃ : rationalChowReindex h₃ (rationalChowFlatPullback hQ (twoFibreProduct_dmFiniteType hN hS hC i x)
      u flat' 0 zero _ (refinedGysin hN hS hC i x 2 hi b wC)) = wQ) :
    rationalChowReindex h₄ wQ = rationalChowReindex h₅ (rationalChowFlatPullback hQ
      (twoFibreProduct_dmFiniteType hN hS hC i x) u flat' 0 zero _ (refinedGysin hN hS hC i x 2 hi _
        (rationalChowFlatPullback hC hM π flat 1 one d v))) := by
  subst h₁ h₂ h₃ h₄
  subst e₁ e₂ e₃
  simp only [rationalChowReindex_rfl]

/-- A map of stacks that commutes with the maps to the complex numbers up to a cell is a map over the
complex numbers. -/
theorem exists_overHom {X Y : StackOver (Spec (CommRingCat.of ℂ))} (f : StackInGroupoids.Hom X.X Y.X)
    (e : Cell(X.X, schemeStack (Spec (CommRingCat.of ℂ)); f.vcomp Y.toBase, X.toBase)) :
    ∃ j : StackOver.Hom X Y, j.left = f :=
  ⟨Over.homMk f (hom_schemeStack_eq_of_iso e), rfl⟩

/-- The node of the glued curves lies over the complex numbers. -/
theorem OneNodeFamily.exists_overHom_node {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {k : ℕ}
    {T : PrestableTheory Y k β} {D : StackOver (Spec (CommRingCat.of ℂ))} (γ : StackOver.Hom D T.base)
    {L R : StackInGroupoids.{0}} {πL : StackInGroupoids.Hom L D.X} {πR : StackInGroupoids.Hom R D.X}
    (N : OneNodeFamily (pulledCurves γ.left T.q) πL πR) :
    ∃ j : StackOver.Hom D curves(T), j.left = node(N,γ,T) := by
  have hγ : γ.left.vcomp T.theory.b = D.toBase := StackOver.Hom.comm γ
  refine exists_overHom (Y := curves(T)) node(N,γ,T) ?_
  exact Bicategory.associator (B := SchPseudofunctor.{0}) (N.s.vcomp N.l) _ (T.q.vcomp T.theory.b) ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (N.s.vcomp N.l)
      ((Bicategory.associator (B := SchPseudofunctor.{0}) _ T.q T.theory.b).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (twoFibreProductComm γ.left T.q).symm T.theory.b ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) (pulledCurves γ.left T.q) γ.left T.theory.b) ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) (N.s.vcomp N.l) (pulledCurves γ.left T.q)
      (γ.left.vcomp T.theory.b)).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      (Bicategory.associator (B := SchPseudofunctor.{0}) N.s N.l (pulledCurves γ.left T.q) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) N.s N.overL.symm ≪≫ N.sectionL.symm)
      (γ.left.vcomp T.theory.b) ≪≫
    Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (γ.left.vcomp T.theory.b) ≪≫ eqToIso hγ

/-- The number of marks of the glued curve. -/
theorem oneNodeMarks_card {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂} (e : OneNodeMarks i₁ i₂ ≃ Fin k) :
    (n₁ : ℤ) + n₂ = k + 2 := by
  have h := Fintype.card_congr e
  have h₁ : Fintype.card {t : Fin n₁ // t ≠ i₁} = n₁ - 1 := by simp
  have h₂ : Fintype.card {t : Fin n₂ // t ≠ i₂} = n₂ - 1 := by simp
  rw [Fintype.card_fin, show Fintype.card (OneNodeMarks i₁ i₂) =
    Fintype.card ({t : Fin n₁ // t ≠ i₁} ⊕ {t : Fin n₂ // t ≠ i₂}) from Fintype.card_congr (Equiv.refl _),
    Fintype.card_sum, h₁, h₂] at h
  have := i₁.2
  have := i₂.2
  omega

/-- The obstruction complexes along the two steps from the glued maps to the stable maps. -/
theorem exists_pulledObstruction_iso {M C B 𝒞 Q D : StackInGroupoids.{0}} {hM : IsDeligneMumford M}
    {hC : IsDeligneMumford C} {hQ : IsDeligneMumford Q} {hB : IsAlgebraicStack B} {h𝒞 : IsAlgebraicStack 𝒞}
    {hD : IsAlgebraicStack D} {p : StackInGroupoids.Hom M B} {κ : StackInGroupoids.Hom C 𝒞}
    {q : StackInGroupoids.Hom Q D} (E : RelativePerfectObstructionTheory p hM hB)
    (F : RelativePerfectObstructionTheory κ hC h𝒞) (E' : RelativePerfectObstructionTheory q hQ hD)
    (π : StackInGroupoids.Hom C M) (t : StackInGroupoids.Hom 𝒞 B) (ν : StackInGroupoids.Hom Q C)
    (j : StackInGroupoids.Hom D 𝒞) (g : StackInGroupoids.Hom Q M) (c : Cell(C, B; π.vcomp p, κ.vcomp t))
    (c' : Cell(Q, 𝒞; ν.vcomp κ, q.vcomp j)) (h : E.IsBaseChangeCompatible F π t c)
    (h' : F.IsBaseChangeCompatible E' ν j c') (ν_over : Cell(Q, M; ν.vcomp π, g)) :
    Nonempty (@Iso (DerivedCategory.{1} (DifferentialStackModules Q)) inferInstance
      (DerivedCategory.Q.obj E'.resolution)
      ((dmStackDerivedPullback g hM hQ).obj (DerivedCategory.Q.obj E.resolution))) := by
  obtain ⟨a, -⟩ := h
  obtain ⟨b, -⟩ := h'
  obtain ⟨comp⟩ := nonempty_dmStackDerivedPullback_comp_iso (f := π) (g := ν) (k := ν.vcomp π) rfl hM hC hQ
  exact ⟨b.symm ≪≫ (dmStackDerivedPullback ν hC hQ).mapIso a.symm ≪≫ comp.app _ ≪≫
    (dmEtaleDerivedTwoMorphism hM hQ ν_over).app _⟩

/-- The class of the glued maps, from the smoothing family and the node of the glued curves. -/
theorem exists_nodeClass_of_node {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)}
    {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    {Q D : StackOver (Spec (.of ℂ))} (hM : IsSeparatedDMFiniteType M(Y,k,β)) (hQ : IsSeparatedDMFiniteType Q)
    {x : StackOver.Hom Q M(Y,n₁,β₁)} {y : StackOver.Hom Q M(Y,n₂,β₂)} {g : StackOver.Hom Q M(Y,k,β)}
    (G : OneNodeCutGluing Y i₁ i₂ e x y g) {T : PrestableTheory Y k β} (μ : T.CurveModel) {r₁ r₀ : ℕ}
    (W : BehrendFantechiConeWitness (E := T.theory.pot) hM T.theory.hB_dim T.map r₁ r₀) {d m b : ℤ}
    (hd : (k : ℤ) - 3 + (r₀ : ℤ) - r₁ = d) (hv : virtualFundamentalClass Y k β d = rationalChowReindex hd
      (behrendFantechiVirtualClass hM T.theory.hB_dim T.map T.theory.pot W))
    (hD : SmoothAlgebraicStackOfDimension D b) (hb : b + 2 = (k : ℤ) - 2) (hm : b + (r₀ : ℤ) - r₁ = m)
    (q : StackOver.Hom Q D) (U : StableMapMarkedCotangentPresentation Y k β hM.1)
    (κ : StackOver.Hom curve(U,M(Y,k,β)) curves(T)) (ν : StackOver.Hom Q curve(U,M(Y,k,β)))
    (j : StackOver.Hom D curves(T)) (c' : Cell(Q.X, T.C; ν.left.vcomp κ.left, q.left.vcomp j.left))
    (cart : IsTwoCartesian U.π κ.left T.p T.q) (hν : G.IsNode U ν.left)
    (etale : IsRepresentableWith (HoldsViaSome @Etale)
      (show Q.X.toSchPseudofunctor ⟶ (twoFibreProductStack κ.left j.left).toSchPseudofunctor from
        twoFibreProductLift.{0, 1} κ.left j.left ν.left q.left c'))
    (π : StackOver.Hom curve(U,M(Y,k,β)) M(Y,k,β)) (hπ : π.left = U.π) (A : GWSmoothingAmbient π)
    (h : StackOver.Hom A.total curves(T)) {s : ℤ} {l : ℕ} (hs : SmoothAlgebraicStackOfDimension A.total s)
    (hNs : SmoothAlgebraicStackOfDimension A.nodes (s - 2)) (hl : (k : ℤ) - 2 + l = s)
    (hpl : IsPureRelativeDimensionDMStacks h.left l)
    (sm : IsRepresentableWith (HoldsViaSome @Smooth) h.left)
    (sep : IsRepresentableWith IsSeparatedHom h.left)
    (dbl : IsSeparatedDMFiniteType (StackOver.twoFibreProduct h h))
    (tot : Nonempty (Cell(U.U, T.C; A.toTotal.left.vcomp h.left, κ.left)))
    (n : StackInGroupoids.Hom (twoFibreProductStack h.left j.left) A.nodes.X)
    (hn : IsRepresentableWith (HoldsViaSome @Etale) n)
    (inc : Nonempty (Cell(twoFibreProductStack h.left j.left, A.total.X; n.vcomp A.inc.left,
      TauCeti.Stack.twoFiberProduct.fst.{1, 0} h.left j.left))) :
    ∃ (E' : RelativePerfectObstructionTheory (X := Q.X) (Y := D.X) q.left hQ.1 hD.1)
      (_ : Nonempty (@Iso (DerivedCategory.{1} (DifferentialStackModules Q.X)) inferInstance
        (DerivedCategory.Q.obj E'.resolution) ((dmStackDerivedPullback g.left T.theory.hM hQ.1).obj
          (DerivedCategory.Q.obj T.theory.pot.resolution))))
      (W' : BehrendFantechiConeWitness (E := E') hQ hD q r₁ r₀),
      G.IsNodeClass (rationalChowReindex hm (behrendFantechiVirtualClass hQ hD q E' W')) := by
  obtain ⟨chart, et, sur⟩ := qrrMarkedChart U
  have hC : IsSeparatedDMFiniteType curve(U,M(Y,k,β)) := qrrMarkedDM U π hπ chart et sur
  have hf := qrrMarkedFlat U
  rw [← hπ] at hf
  have h𝒞 := μ.curves_smooth
  obtain ⟨ν_over⟩ := hν.nonempty_iso
  have cart' : IsTwoCartesian π.left κ.left T.map.left
      (Over.homMk T.q rfl : StackOver.Hom curves(T) T.base).left := by
    rw [hπ]
    exact cart
  obtain ⟨c, F, compF, WF, hdF, hF⟩ := exists_flatBaseChange_class hM hC T.theory.hB_dim h𝒞 T.map κ π
    (Over.homMk T.q rfl) cart' T.flat hf.1 hf.2 (by push_cast; ring) T.theory.pot W
  obtain ⟨at₀⟩ : Nonempty (SmoothAtlas D.X.toSchPseudofunctor) := hD.1.2
  obtain ⟨E', -, compE, ranks⟩ := F.exists_etaleBaseChange hQ.1 hD.1 ν.left j.left c' etale
    (.ofSmoothAtlas hQ.1 hD.1 at₀)
  obtain ⟨W'⟩ := relativeBehrendFantechiConePresentation hQ hD q E'
    (RelativePerfectObstructionTheory.coneHypotheses_of_hasRanks hQ hD q E' (ranks r₁ r₀ WF.geometry.ranks))
  obtain ⟨u, hu, flat', zero, hdQ, hE⟩ := exists_refinedGysin_eq_of_smoothBase hC hQ A.nodesDM A.totalDM h𝒞
    hD hb hs hl hNs κ A.toTotal h sm sep hpl dbl tot A.inc A.regular j n hn inc ν q c' etale F WF E' compE W'
  have hdm : d + ((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = m := by
    push_cast
    linarith
  refine ⟨E', exists_pulledObstruction_iso T.theory.pot F E' π.left T.q ν.left j.left g.left c c' compF compE
    (eqToIso (congrArg ν.left.vcomp hπ) ≪≫ ν_over), W', ?_⟩
  exact OneNodeCutGluing.isNodeClass_of_data ⟨hM, hQ, U, ν.left, hν, hC, π, hπ, hf.1, hf.2, A, u, hu, flat', zero, d, hdm,
    nodeClass_eq_of_steps hM hC A.totalDM A.nodesDM hQ π hf.1 hf.2 A.toTotal A.inc A.regular u flat' zero
      _ _ _ _ hd hdF hdQ hm hdm hv hF hE⟩

/-- The class of the glued maps, from the étale map to the stable maps with a glued curve. -/
theorem exists_nodeClass_of_etale {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)}
    {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    {Q D : StackOver (Spec (.of ℂ))} (hM : IsSeparatedDMFiniteType M(Y,k,β)) (hQ : IsSeparatedDMFiniteType Q)
    {x : StackOver.Hom Q M(Y,n₁,β₁)} {y : StackOver.Hom Q M(Y,n₂,β₂)} {g : StackOver.Hom Q M(Y,k,β)}
    (G : OneNodeCutGluing Y i₁ i₂ e x y g) {T₁ : PrestableTheory Y n₁ β₁} {T₂ : PrestableTheory Y n₂ β₂}
    {T : PrestableTheory Y k β} {r₁ r₀ : ℕ}
    (W : BehrendFantechiConeWitness (E := T.theory.pot) hM T.theory.hB_dim T.map r₁ r₀) {d m b : ℤ}
    (hd : (k : ℤ) - 3 + (r₀ : ℤ) - r₁ = d) (hv : virtualFundamentalClass Y k β d = rationalChowReindex hd
      (behrendFantechiVirtualClass hM T.theory.hB_dim T.map T.theory.pot W))
    (hD : SmoothAlgebraicStackOfDimension D b) (hb : b + 2 = (k : ℤ) - 2) (hm : b + (r₀ : ℤ) - r₁ = m)
    (a₁ : StackOver.Hom D T₁.base) (a₂ : StackOver.Hom D T₂.base)
    (cart : IsTwoCartesian a₁.left a₂.left T₁.base.toBase T₂.base.toBase) (q : StackOver.Hom Q D)
    (e₁ : Cell(Q.X, T₁.B; x.left.vcomp T₁.p, q.left.vcomp a₁.left))
    (e₂ : Cell(Q.X, T₂.B; y.left.vcomp T₂.p, q.left.vcomp a₂.left))
    (etale : ∀ (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel) (γ : StackOver.Hom D T.base)
      (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
        (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
        (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
      (c : Cell(Q.X, T.B; g.left.vcomp T.p, q.left.vcomp γ.left)), IsGluedCell μ μ₁ μ₂ G H e₁ e₂ c →
      IsRepresentableWith (HoldsViaSome @Etale)
        (show Q.X.toSchPseudofunctor ⟶ (twoFibreProductStack T.p γ.left).toSchPseudofunctor from
          twoFibreProductLift.{0, 1} T.p γ.left g.left q.left c)) :
    ∃ c : rationalChowGroup Q.X m, G.IsNodeClass c ∧ IsGluedVirtualClass x y g c := by
  refine Classical.byContradiction fun goal => ?_
  obtain ⟨μ₁⟩ := T₁.exists_curveModel
  obtain ⟨μ₂⟩ := T₂.exists_curveModel
  obtain ⟨μ⟩ := T.exists_curveModel
  obtain ⟨γ, ⟨H⟩⟩ := exists_gluedBase i₁ i₂ e μ μ₁ μ₂ a₁ a₂
  obtain ⟨c, hc⟩ := exists_gluedCell μ μ₁ μ₂ G H e₁ e₂
  obtain ⟨N, hN⟩ := exists_nodeFamily hD.1 ⟨eqToIso ((Over.w a₁).trans (Over.w γ).symm)⟩
    ⟨eqToIso ((Over.w a₂).trans (Over.w γ).symm)⟩ H
  obtain ⟨j, hj⟩ := OneNodeFamily.exists_overHom_node γ N
  obtain ⟨κ, ν, c', hκ, hν, hc'⟩ := exists_nodePoint μ μ₁ μ₂ hD.1 G H e₁ e₂ c hc N hN
    (etale μ μ₁ μ₂ γ H c hc) (chosenStableMapMarkedCotangentPresentation Y k β hM.1)
  obtain ⟨A, h, h₀, s, l, hs, hNs, hl, hpl, sq, sm, sm₀, sep, dbl, tot⟩ := μ.exists_smoothingAmbient _
    (Over.homMk (chosenStableMapMarkedCotangentPresentation Y k β hM.1).π rfl) rfl κ hκ
  obtain ⟨n, hn, inc⟩ := exists_nodalLocus_etale μ μ₁ μ₂ hD.1 cart H N hN A h h₀ sq sm₀ sm hD hb hs hNs hl hpl
  generalize node(N,γ,T) = t at hj c' hc' n hn inc
  subst hj
  obtain ⟨E', iso, W', hW⟩ := exists_nodeClass_of_node hM hQ G μ W hd hv hD hb hm q _ κ ν j c' hκ hν hc'
    _ rfl A h hs hNs hl hpl sm sep dbl tot n hn inc
  exact goal ⟨_, hW, ⟨T₁, T₂, T, D, b, hD, a₁, a₂, cart, hQ, q, ⟨e₁.symm⟩, ⟨e₂.symm⟩, E', iso, r₁, r₀, W', hm,
    rfl⟩⟩

end HodgeAtoms
