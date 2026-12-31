module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.piece_product_theory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.coincidence_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.prestable_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_curves
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_node
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_nodal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_obstruction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.etale_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.smooth_cotangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.triangle_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_dimension
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map

import HodgeAtoms.Nodes.«def».stack_layer.representable_with.true_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_product
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "dimY(" Y ")" => TopologicalSpace.dim (SmoothProjectiveComplexVariety.over Y).left
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
/-- The square of a scheme over the base. -/
local notation "sq(" Y ")" => Over.mk (pullback.fst (Over.hom Y) (Over.hom Y) ≫ Over.hom Y)
/-- The value of the stable maps at the mark `i`. -/
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))
/-- The map from the matched stack to `X` given by `x` on `P`. -/
local notation "matched(" test "," ι "," x "," X ")" =>
  ((show (StackOver.twoFibreProduct test ι).toOver ⟶ StackOver.toOver X from
    StackOver.twoFibreProductFst test ι ≫ x) : StackOver.Hom (StackOver.twoFibreProduct test ι) X)

local notation "Mod[" X "]" => DifferentialStackModules X
local notation "SDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "deg(" X "," n ")" => singleFunctor (DifferentialStackModules X) n
local notation "single(" g "," hX "," hY "," n "," M ")" =>
  ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism g hX hY) n M

/-- The composite of two maps of stacks over the complex numbers. -/
local notation "over(" X "," Y "," Z ";" f "," g ")" =>
  (@CategoryStruct.comp _ _ (StackOver.toOver X) (StackOver.toOver Y) (StackOver.toOver Z) f g :
    StackOver.Hom X Z)
/-- The curves of the maps to `Y` of the piece `T`, pulled back to `W ⟶ D` along `z` and `a`, with
their map to `Y`. -/
local notation "maps(" T "," w "," z "," a "," e ")" => Pseudofunctor.StrongTrans.vcomp
  (pulledFamilyMap (PrestableTheory.p T) (PrestableTheory.q T) w z a e)
  (StableMapRelativePOTData.F (PrestableTheory.theory T))

/-- On the locus where two values agree, both values are the common value. -/
private theorem diagonal_cells {Y : Over (Spec (.of ℂ))} {P : StackOver (Spec (.of ℂ))}
    (test : StackOver.Hom P (schemeOverStack sq(Y))) (i : StackOver.Hom (schemeOverStack Y) (schemeOverStack sq(Y)))
    (hi : i.left = schemeStackMap (pullback.lift (𝟙 Y.left) (𝟙 Y.left) rfl)) (pr : pullback Y.hom Y.hom ⟶ Y.left)
    (hpr : pullback.lift (𝟙 Y.left) (𝟙 Y.left) rfl ≫ pr = 𝟙 _) :
    Nonempty (Cell((StackOver.twoFibreProduct test i).X, schemeStack Y.left;
      (StackOver.twoFibreProductFst test i).left.vcomp (test.left.vcomp (schemeStackMap pr)),
      (StackOver.twoFibreProductSnd test i).left)) := by
  have h : i.left.vcomp (schemeStackMap pr) = Pseudofunctor.StrongTrans.id _ := by
    rw [hi, ← schemeStackMap_comp_eq, hpr, Stack.schemeStackMap_id_eq]
    rfl
  exact ⟨(Bicategory.associator (B := SchPseudofunctor.{0}) _ test.left (schemeStackMap pr)).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (twoFibreProductComm test.left i.left)
      (schemeStackMap pr) ≪≫
    Bicategory.associator (B := SchPseudofunctor.{0}) _ i.left (schemeStackMap pr) ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ (eqToIso h) ≪≫
    Bicategory.rightUnitor (B := SchPseudofunctor.{0}) _⟩

/-- A map to a scheme over the complex numbers lies over the complex numbers. -/
private theorem base_cell {Y : Over (Spec (.of ℂ))} {P D : StackOver (Spec (.of ℂ))}
    (test : StackOver.Hom P (schemeOverStack sq(Y))) (p : StackOver.Hom P D)
    (pr : pullback Y.hom Y.hom ⟶ Y.left) (hpr : pr ≫ Y.hom = pullback.fst Y.hom Y.hom ≫ Y.hom) :
    Nonempty (Cell(P.X, schemeStack (Spec (CommRingCat.of ℂ));
      (test.left.vcomp (schemeStackMap pr)).vcomp (schemeStackMap Y.hom), p.left.vcomp D.toBase)) := by
  have h₁ : (schemeStackMap pr).vcomp (schemeStackMap Y.hom) = (schemeOverStack sq(Y)).toBase := by
    rw [← schemeStackMap_comp_eq, hpr]
    rfl
  have h₂ : test.left.vcomp (schemeOverStack sq(Y)).toBase = P.toBase := StackOver.Hom.comm test
  have h₃ : p.left.vcomp D.toBase = P.toBase := StackOver.Hom.comm p
  exact ⟨Bicategory.associator (B := SchPseudofunctor.{0}) test.left (schemeStackMap pr)
      (schemeStackMap Y.hom) ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) test.left (eqToIso h₁) ≪≫
    eqToIso (h₂.trans h₃.symm)⟩

/-- The obstruction theory of the stable maps, pulled back to a stack that is étale over a base change. -/
private theorem exists_pulledTheory {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {k : ℕ}
    {Q D : StackOver (Spec (.of ℂ))} {b : ℤ} (hQ : IsSeparatedDMFiniteType Q)
    (hD : SmoothAlgebraicStackOfDimension D b) (T : PrestableTheory Y k β) {r₁ r₀ : ℕ}
    (ranks₀ : T.theory.pot.HasRanks r₁ r₀) (q : StackOver.Hom Q D)
    (g : StackOver.Hom Q M(Y,k,β)) (γ : StackOver.Hom D T.base)
    (c : Cell(Q.X, T.B; g.left.vcomp T.p, q.left.vcomp γ.left))
    (etale : IsRepresentableWith (HoldsViaSome @Etale)
      (show Q.X.toSchPseudofunctor ⟶ (twoFibreProductStack T.p γ.left).toSchPseudofunctor from
        twoFibreProductLift.{0, 1} T.p γ.left g.left q.left c))
    (at₀ : SmoothAtlas D.X.toSchPseudofunctor) :
    ∃ E' : RelativePerfectObstructionTheory (X := Q.X) (Y := D.X) q.left hQ.1 hD.1,
      E'.presentation = .ofSmoothAtlas hQ.1 hD.1 at₀ ∧
      T.theory.pot.IsBaseChangeCompatible E' g.left γ.left c ∧
      Nonempty (BehrendFantechiConeWitness (E := E') hQ hD q r₁ r₀) := by
  obtain ⟨E', pres, compat, ranks⟩ := T.theory.pot.exists_etaleBaseChange hQ.1 hD.1 g.left γ.left c
    etale (.ofSmoothAtlas hQ.1 hD.1 at₀)
  exact ⟨E', pres, compat, relativeBehrendFantechiConePresentation hQ hD q E'
    (RelativePerfectObstructionTheory.coneHypotheses_of_hasRanks hQ hD q E' (ranks r₁ r₀ ranks₀))⟩

/-- The curves of the first or second piece, pulled back to the glued maps. -/
private theorem pulled_piece_isDeligneMumford {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {n : ℕ}
    {Q P D : StackOver (Spec (.of ℂ))} (hQ : IsSeparatedDMFiniteType Q) (T : PrestableTheory Y n β)
    (f : StackOver.Hom Q P) (p : StackOver.Hom P D) (x : StackOver.Hom P M(Y,n,β))
    (a : StackOver.Hom D T.base) (c : Cell(P.X, T.B; x.left.vcomp T.p, p.left.vcomp a.left)) :
    IsDeligneMumford (twoFibreProductStack (f.left.vcomp p.left) (pulledCurves a.left T.q)) :=
  (T.pulled_isProperNodalFamily hQ over(Q,P,D;f,p) over(Q,P,M(Y,n,β);f,x) a
    (Bicategory.associator (B := SchPseudofunctor.{0}) f.left x.left T.p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) f.left c ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) f.left p.left a.left).symm)).choose

/-- The triangle of the glued maps, for the values at the two sections of the pieces. -/
private theorem exists_section_triangle {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)}
    {n₁ n₂ k : ℕ} {Q P D : StackOver (Spec (.of ℂ))} {b : ℤ} (hQ : IsSeparatedDMFiniteType Q)
    (hP : IsSeparatedDMFiniteType P) (hD : SmoothAlgebraicStackOfDimension D b)
    (x : StackOver.Hom P M(Y,n₁,β₁)) (y : StackOver.Hom P M(Y,n₂,β₂))
    {T₁ : PrestableTheory Y n₁ β₁} {T₂ : PrestableTheory Y n₂ β₂} {T : PrestableTheory Y k β}
    {a₁ : StackOver.Hom D T₁.base} {a₂ : StackOver.Hom D T₂.base} (γ : StackOver.Hom D T.base)
    (p : StackOver.Hom P D) (f : StackOver.Hom Q P) (g : StackOver.Hom Q M(Y,k,β))
    (hp : IsRepresentableWith (fun _ _ _ => True) p.left)
    (hf : IsRepresentableWith (fun _ _ _ => True) f.left)
    (e₁ : Cell(P.X, T₁.B; x.left.vcomp T₁.p, p.left.vcomp a₁.left))
    (e₂ : Cell(P.X, T₂.B; y.left.vcomp T₂.p, p.left.vcomp a₂.left))
    (c : Cell(Q.X, T.B; g.left.vcomp T.p, (f.left.vcomp p.left).vcomp γ.left))
    {N : OneNodeFamily (pulledCurves γ.left T.q) (pulledCurves a₁.left T₁.q) (pulledCurves a₂.left T₂.q)}
    (F : GluedMaps (p := p.left) (q := f.left.vcomp p.left) N f.left (Iso.refl _) Y.scheme)
    (mL : Nonempty (Cell(_, schemeStack Y.scheme; maps(T₁,p.left,x.left,a₁.left,e₁), F.fL)))
    (mR : Nonempty (Cell(_, schemeStack Y.scheme; maps(T₂,p.left,y.left,a₂.left,e₂), F.fR)))
    (m : Nonempty (Cell(_, schemeStack Y.scheme; maps(T,(f.left.vcomp p.left),g.left,γ.left,c), F.f)))
    (E : RelativePerfectObstructionTheory (X := P.X) (Y := D.X) p.left hP.1 hD.1)
    (hE : ∃ a, E.presentation = .ofSmoothAtlas hP.1 hD.1 a)
    (i : (dmStackDerivedPullback x.left T₁.theory.hM hP.1).obj
          (DerivedCategory.Q.obj T₁.theory.pot.resolution) ⊞
        (dmStackDerivedPullback y.left T₂.theory.hM hP.1).obj
          (DerivedCategory.Q.obj T₂.theory.pot.resolution) ≅ DerivedCategory.Q.obj E.resolution)
    (hi : i.hom ≫ E.morphism = biprod.desc
      ((dmStackDerivedPullback x.left T₁.theory.hM hP.1).map T₁.theory.pot.morphism ≫
        (RelativeDmCotangentDescent T₁.theory.hM hP.1 T₁.theory.hB hD.1 T₁.p p.left x.left a₁.left e₁
          T₁.theory.pot.presentation E.presentation).val)
      ((dmStackDerivedPullback y.left T₂.theory.hM hP.1).map T₂.theory.pot.morphism ≫
        (RelativeDmCotangentDescent T₂.theory.hM hP.1 T₂.theory.hB hD.1 T₂.p p.left y.left a₂.left e₂
          T₂.theory.pot.presentation E.presentation).val))
    {R : RelativeDmCotangentPresentation (f.left.vcomp p.left)}
    (hR : ∃ a, R = .ofSmoothAtlas hQ.1 hD.1 a) (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ))))
    (u : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
    (ε₁ : Cell(Q.X, schemeStack Y.scheme; f.left.vcomp F.valueL, u))
    (ε₂ : Cell(Q.X, schemeStack Y.scheme; f.left.vcomp F.valueR, u))
    (d₁ : Cell(P.X, schemeStack (Spec (CommRingCat.of ℂ)); F.valueL.vcomp (schemeStackMap Y.structureMap),
      p.left.vcomp D.toBase))
    (d₂ : Cell(P.X, schemeStack (Spec (CommRingCat.of ℂ)); F.valueR.vcomp (schemeStackMap Y.structureMap),
      p.left.vcomp D.toBase))
    (A : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap)) {Ω : Mod[schemeStack Y.scheme]}
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack Y.scheme).toSchPseudofunctor)) Ω)
    (φ : (deg(schemeStack Y.scheme,0)).obj Ω ≅ A.cotangentObject (SDM Y.scheme) hS) :
    ∃ tri : CoincidenceTriangle hQ.1 hS E ((dmStackDerivedPullback g.left T.theory.hM hQ.1).obj
        (DerivedCategory.Q.obj T.theory.pot.resolution)) F.valueL F.valueR
        (schemeStackMap Y.structureMap) D.toBase f.left u ε₁ ε₂ d₁ d₂ A φ,
      ∀ dQ : Cell(Q.X, schemeStack (Spec (CommRingCat.of ℂ)); u.vcomp (schemeStackMap Y.structureMap),
          (f.left.vcomp p.left).vcomp D.toBase),
        single(u,(SDM Y.scheme),hQ.1,0,Ω) ≫ (tri.ω₂ ≫ tri.j) ≫
            ((dmStackDerivedPullback g.left T.theory.hM hQ.1).map T.theory.pot.morphism ≫
              (RelativeDmCotangentDescent T.theory.hM hQ.1 T.theory.hB hD.1 T.p (f.left.vcomp p.left)
                g.left γ.left c T.theory.pot.presentation R).val) =
          (dmStackDerivedPullback u (SDM Y.scheme) hQ.1).map φ.hom ≫
            (RelativeDmCotangentDescent (SDM Y.scheme) hQ.1 hS hD.1 (schemeStackMap Y.structureMap)
              (f.left.vcomp p.left) u D.toBase dQ A R).val := by
  obtain ⟨hWL, hπL⟩ := T₁.pulled_isProperNodalFamily hP p x a₁ e₁
  obtain ⟨hWR, hπR⟩ := T₂.pulled_isProperNodalFamily hP p y a₂ e₂
  obtain ⟨hU, hπ⟩ := T.pulled_isProperNodalFamily hQ over(Q,P,D;f,p) g γ c
  have hL := T₁.pulled_isFamilyObstructionArrow hP p hp x a₁ e₁ hD.1 hE F.fL mL
  have hR' := T₂.pulled_isFamilyObstructionArrow hP p hp y a₂ e₂ hD.1 hE F.fR mR
  have hψ := T.pulled_isFamilyObstructionArrow hQ over(Q,P,D;f,p)
    (IsRepresentableWith.true_comp f.left p.left hf hp) g γ c hD.1 hR F.f m
  exact exists_coincidenceTriangle_node Y.structureMap (N := N) hS D.toBase hWL hWR
    (pulled_piece_isDeligneMumford hQ T₁ f p x a₁ e₁) (pulled_piece_isDeligneMumford hQ T₂ f p y a₂ e₂)
    hU hπL hπR hπ F E _ _ hL hR' i hi R _ hψ u ε₁ ε₂ d₁ d₂ A hΩ φ

/-- A coincidence triangle is carried along an isomorphism of its complex, together with an arrow out of
the complex. -/
private theorem exists_transported_triangle {Q W D : StackInGroupoids.{0}} {S Y : Scheme.{0}}
    {hW : IsDeligneMumford W} {hQ : IsDeligneMumford Q} {hD : IsAlgebraicStack D}
    {hS : IsAlgebraicStack (schemeStack S)} {p : StackInGroupoids.Hom W D}
    {E : RelativePerfectObstructionTheory p hW hD} {G G' L : DerivedCategory Mod[Q]}
    {t₁ t₂ : StackInGroupoids.Hom W (schemeStack Y)} {y : StackInGroupoids.Hom (schemeStack Y) (schemeStack S)}
    {d : StackInGroupoids.Hom D (schemeStack S)} {g : StackInGroupoids.Hom Q W}
    {u : StackInGroupoids.Hom Q (schemeStack Y)}
    {ε₁ : Cell(Q, schemeStack Y; g.vcomp t₁, u)} {ε₂ : Cell(Q, schemeStack Y; g.vcomp t₂, u)}
    {d₁ : Cell(W, schemeStack S; t₁.vcomp y, p.vcomp d)}
    {d₂ : Cell(W, schemeStack S; t₂.vcomp y, p.vcomp d)}
    {A : RelativeDmCotangentPresentation y} {Ω : Mod[schemeStack Y]}
    {φ : (deg(schemeStack Y,0)).obj Ω ≅ A.cotangentObject (SDM Y) hS}
    (tri : CoincidenceTriangle hQ hS E G t₁ t₂ y d g u ε₁ ε₂ d₁ d₂ A φ)
    (ζ : G ≅ G') {s₁ s₂ : StackInGroupoids.Hom W (schemeStack Y)} (κ₁ : Cell(W, schemeStack Y; t₁, s₁))
    (κ₂ : Cell(W, schemeStack Y; t₂, s₂))
    (η₁ : Cell(Q, schemeStack Y; g.vcomp s₁, u)) (η₂ : Cell(Q, schemeStack Y; g.vcomp s₂, u))
    (c₁ : Cell(W, schemeStack S; s₁.vcomp y, p.vcomp d))
    (c₂ : Cell(W, schemeStack S; s₂.vcomp y, p.vcomp d)) (ψ : G ⟶ L) (ψ' : G' ⟶ L) (h : ζ.hom ≫ ψ' = ψ) :
    ∃ tri' : CoincidenceTriangle hQ hS E G' s₁ s₂ y d g u η₁ η₂ c₁ c₂ A φ,
      ∀ χ, single(u,(SDM Y),hQ,0,Ω) ≫ (tri.ω₂ ≫ tri.j) ≫ ψ = χ →
        single(u,(SDM Y),hQ,0,Ω) ≫ (tri'.ω₂ ≫ tri'.j) ≫ ψ' = χ := by
  obtain ⟨tri', hω, hj⟩ := tri.exists_of_iso ζ ⟨κ₁⟩ ⟨κ₂⟩ η₁ η₂ c₁ c₂
  refine ⟨tri', fun χ hχ => Eq.trans (congrArg _ ?_) hχ⟩
  rw [hω, hj, ← h]
  simp only [Category.assoc]

/-- The obstruction theory of the glued maps and its triangle, from the glued curves. -/
private theorem exists_gluedTheory_of_curves {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)}
    {n₁ n₂ k : ℕ} {Q P D : StackOver (Spec (.of ℂ))} {b : ℤ} (hQ : IsSeparatedDMFiniteType Q)
    (hP : IsSeparatedDMFiniteType P) (hD : SmoothAlgebraicStackOfDimension D b)
    (x : StackOver.Hom P M(Y,n₁,β₁)) (y : StackOver.Hom P M(Y,n₂,β₂))
    {T₁ : PrestableTheory Y n₁ β₁} {T₂ : PrestableTheory Y n₂ β₂} {T : PrestableTheory Y k β}
    {a₁ : StackOver.Hom D T₁.base} {a₂ : StackOver.Hom D T₂.base} (γ : StackOver.Hom D T.base)
    (p : StackOver.Hom P D) (f : StackOver.Hom Q P) (g : StackOver.Hom Q M(Y,k,β))
    (hp : IsRepresentableWith (fun _ _ _ => True) p.left)
    (hf : IsRepresentableWith (fun _ _ _ => True) f.left)
    (e₁ : Cell(P.X, T₁.B; x.left.vcomp T₁.p, p.left.vcomp a₁.left))
    (e₂ : Cell(P.X, T₂.B; y.left.vcomp T₂.p, p.left.vcomp a₂.left))
    (c : Cell(Q.X, T.B; g.left.vcomp T.p, (f.left.vcomp p.left).vcomp γ.left))
    {N : OneNodeFamily (pulledCurves γ.left T.q) (pulledCurves a₁.left T₁.q) (pulledCurves a₂.left T₂.q)}
    (F : GluedMaps (p := p.left) (q := f.left.vcomp p.left) N f.left (Iso.refl _) Y.scheme)
    (etale : IsRepresentableWith (HoldsViaSome @Etale)
      (show Q.X.toSchPseudofunctor ⟶ (twoFibreProductStack T.p γ.left).toSchPseudofunctor from
        twoFibreProductLift.{0, 1} T.p γ.left g.left (f.left.vcomp p.left) c))
    (mL : Nonempty (Cell(_, schemeStack Y.scheme; maps(T₁,p.left,x.left,a₁.left,e₁), F.fL)))
    (mR : Nonempty (Cell(_, schemeStack Y.scheme; maps(T₂,p.left,y.left,a₂.left,e₂), F.fR)))
    (m : Nonempty (Cell(_, schemeStack Y.scheme; maps(T,(f.left.vcomp p.left),g.left,γ.left,c), F.f)))
    (E : RelativePerfectObstructionTheory (X := P.X) (Y := D.X) p.left hP.1 hD.1)
    (at₀ : SmoothAtlas D.X.toSchPseudofunctor) (hE : E.presentation = .ofSmoothAtlas hP.1 hD.1 at₀)
    (i : (dmStackDerivedPullback x.left T₁.theory.hM hP.1).obj
          (DerivedCategory.Q.obj T₁.theory.pot.resolution) ⊞
        (dmStackDerivedPullback y.left T₂.theory.hM hP.1).obj
          (DerivedCategory.Q.obj T₂.theory.pot.resolution) ≅ DerivedCategory.Q.obj E.resolution)
    (hi : i.hom ≫ E.morphism = biprod.desc
      ((dmStackDerivedPullback x.left T₁.theory.hM hP.1).map T₁.theory.pot.morphism ≫
        (RelativeDmCotangentDescent T₁.theory.hM hP.1 T₁.theory.hB hD.1 T₁.p p.left x.left a₁.left e₁
          T₁.theory.pot.presentation E.presentation).val)
      ((dmStackDerivedPullback y.left T₂.theory.hM hP.1).map T₂.theory.pot.morphism ≫
        (RelativeDmCotangentDescent T₂.theory.hM hP.1 T₂.theory.hB hD.1 T₂.p p.left y.left a₂.left e₂
          T₂.theory.pot.presentation E.presentation).val))
    {r₁ r₀ : ℕ} (ranks : T.theory.pot.HasRanks r₁ r₀)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ))))
    (u : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
    {t₁ t₂ : StackInGroupoids.Hom P.X (schemeStack Y.scheme)}
    (vL : Cell(P.X, schemeStack Y.scheme; F.valueL, t₁)) (vR : Cell(P.X, schemeStack Y.scheme; F.valueR, t₂))
    (ε₁ : Cell(Q.X, schemeStack Y.scheme; f.left.vcomp t₁, u))
    (ε₂ : Cell(Q.X, schemeStack Y.scheme; f.left.vcomp t₂, u))
    (d₁ : Cell(P.X, schemeStack (Spec (CommRingCat.of ℂ)); t₁.vcomp (schemeStackMap Y.structureMap),
      p.left.vcomp D.toBase))
    (d₂ : Cell(P.X, schemeStack (Spec (CommRingCat.of ℂ)); t₂.vcomp (schemeStackMap Y.structureMap),
      p.left.vcomp D.toBase)) :
    ∃ (E' : RelativePerfectObstructionTheory (X := Q.X) (Y := D.X) (f.left.vcomp p.left) hQ.1 hD.1)
      (_ : Nonempty (@Iso (DerivedCategory.{1} Mod[Q.X]) inferInstance
        (DerivedCategory.Q.obj E'.resolution) ((dmStackDerivedPullback g.left T.theory.hM hQ.1).obj
          (DerivedCategory.Q.obj T.theory.pot.resolution))))
      (_ : BehrendFantechiConeWitness (E := E') hQ hD over(Q,P,D;f,p) r₁ r₀)
      (A : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap)) (Ω : Mod[schemeStack Y.scheme])
      (_ : SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing (schemeStack Y.scheme).toSchPseudofunctor)) Ω)
      (φ : (deg(schemeStack Y.scheme,0)).obj Ω ≅ A.cotangentObject (SDM Y.scheme) hS)
      (tri : CoincidenceTriangle hQ.1 hS E (DerivedCategory.Q.obj E'.resolution) t₁ t₂
        (schemeStackMap Y.structureMap) D.toBase f.left u ε₁ ε₂ d₁ d₂ A φ),
      ∀ dQ : Cell(Q.X, schemeStack (Spec (CommRingCat.of ℂ)); u.vcomp (schemeStackMap Y.structureMap),
          (f.left.vcomp p.left).vcomp D.toBase),
        single(u,(SDM Y.scheme),hQ.1,0,Ω) ≫ (tri.ω₂ ≫ tri.j) ≫ E'.morphism =
          (dmStackDerivedPullback u (SDM Y.scheme) hQ.1).map φ.hom ≫
            (RelativeDmCotangentDescent (SDM Y.scheme) hQ.1 hS hD.1 (schemeStackMap Y.structureMap)
              (f.left.vcomp p.left) u D.toBase dQ A E'.presentation).val := by
  refine Classical.byContradiction fun goal => ?_
  obtain ⟨E', pres, ⟨ζ, hζ⟩, ⟨W⟩⟩ := exists_pulledTheory hQ hD T ranks over(Q,P,D;f,p) g γ c etale at₀
  obtain ⟨A, Ω, hΩ, ⟨φ⟩⟩ := exists_smoothCotangent Y.structureMap hS
  obtain ⟨tri, htri⟩ := exists_section_triangle hQ hP hD x y γ p f g hp hf
    e₁ e₂ c F mL mR m E ⟨at₀, hE⟩ i hi ⟨at₀, pres⟩ hS u
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) f.left vL ≪≫ ε₁)
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) f.left vR ≪≫ ε₂)
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) vL (schemeStackMap Y.structureMap) ≪≫ d₁)
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) vR (schemeStackMap Y.structureMap) ≪≫ d₂) A hΩ φ
  obtain ⟨tri', htri'⟩ := exists_transported_triangle tri ζ vL vR ε₁ ε₂ d₁ d₂ _ _ hζ
  exact goal ⟨E', ⟨ζ.symm⟩, W, A, Ω, hΩ, φ, tri', fun dQ => htri' _ (htri dQ)⟩

/-- The expected dimension of the glued maps, over the stacks of prestable curves of the pieces. -/
private theorem glued_dim {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} (hβ : β₁ + β₂ = β)
    {n₁ n₂ k : ℕ} {r₁ r₀ : ℕ} (h : (k : ℤ) - 3 + (r₀ : ℤ) - r₁ = descendantCycleDim Y k (fun _ => 0) β) :
    (n₁ : ℤ) - 3 + ((n₂ : ℤ) - 3) + (r₀ : ℤ) - r₁ = OneNodeCut.dim Y β₁ β₂ n₁ n₂ := by
  rw [OneNodeCut.dim_eq hβ n₁ n₂ k, ← h]
  ring

/-- **The obstruction theory of the maps from the glued curves.** On the locus where the values at the two
marks agree, the pullback of the obstruction complex of the stable maps of class `β` carries an
obstruction theory over the product of the stacks of prestable curves of the two pieces. This complex is
the cone of the difference of the differentials of the two values, and the differential of the common
value lifts to it. -/
theorem exists_gluedTheory {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} (hβ : β₁ + β₂ = β)
    {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    {P D : StackOver (Spec (.of ℂ))} (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P M(Y,n₁,β₁)) (y : StackOver.Hom P M(Y,n₂,β₂))
    (xy : IsTwoCartesian x.left y.left M(Y,n₁,β₁).toBase M(Y,n₂,β₂).toBase)
    (T₁ : PrestableTheory Y n₁ β₁) (T₂ : PrestableTheory Y n₂ β₂)
    (hD : SmoothAlgebraicStackOfDimension D ((n₁ : ℤ) - 3 + ((n₂ : ℤ) - 3)))
    (a₁ : StackOver.Hom D T₁.base) (a₂ : StackOver.Hom D T₂.base) (p : StackOver.Hom P D)
    (E : RelativePerfectObstructionTheory (X := P.X) (Y := D.X) p.left hP.1 hD.1)
    (hE : IsPrestableProduct T₁ T₂ x y a₁ a₂ p E)
    (hY : IsSeparatedDMFiniteType (schemeOverStack Y.over))
    (hT : IsSeparatedDMFiniteType (schemeOverStack sq(Y.over)))
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ))))
    (test : StackOver.Hom P (schemeOverStack sq(Y.over)))
    (i : StackOver.Hom (schemeOverStack Y.over) (schemeOverStack sq(Y.over)))
    (hi : i.left = schemeStackMap (pullback.lift (𝟙 Y.over.left) (𝟙 Y.over.left) rfl))
    (hv₁ : Nonempty (Cell(P.X, schemeStack Y.over.left;
      test.left.vcomp (schemeStackMap (pullback.fst Y.over.hom Y.over.hom)),
      x.left.vcomp value(Y,n₁,β₁,i₁))))
    (hv₂ : Nonempty (Cell(P.X, schemeStack Y.over.left;
      test.left.vcomp (schemeStackMap (pullback.snd Y.over.hom Y.over.hom)),
      y.left.vcomp value(Y,n₂,β₂,i₂))))
    (g : StackOver.Hom (StackOver.twoFibreProduct test i) M(Y,k,β))
    (G : OneNodeCutGluing Y i₁ i₂ e matched(test,i,x,M(Y,n₁,β₁)) matched(test,i,y,M(Y,n₂,β₂)) g) :
    let Q := StackOver.twoFibreProduct test i
    let f : StackInGroupoids.Hom Q.X P.X := (StackOver.twoFibreProductFst test i).left
    let u : StackInGroupoids.Hom Q.X (schemeStack Y.over.left) := (StackOver.twoFibreProductSnd test i).left
    let hQ : IsSeparatedDMFiniteType Q := twoFibreProduct_dmFiniteType hY hT hP i test
    let s : StackInGroupoids.Hom (schemeStack Y.over.left) (schemeStack (Spec (CommRingCat.of ℂ))) :=
      schemeStackMap Y.over.hom
    let t₁ : StackInGroupoids.Hom P.X (schemeStack Y.over.left) :=
      test.left.vcomp (schemeStackMap (pullback.fst Y.over.hom Y.over.hom))
    let t₂ : StackInGroupoids.Hom P.X (schemeStack Y.over.left) :=
      test.left.vcomp (schemeStackMap (pullback.snd Y.over.hom Y.over.hom))
    let q : StackOver.Hom Q D :=
      @CategoryStruct.comp _ _ Q.toOver P.toOver D.toOver (StackOver.twoFibreProductFst test i) p
    ∃ (T : PrestableTheory Y k β)
      (E' : RelativePerfectObstructionTheory (X := Q.X) (Y := D.X) q.left hQ.1 hD.1)
      (_ : Nonempty (@Iso (DerivedCategory.{1} Mod[Q.X]) inferInstance
        (DerivedCategory.Q.obj E'.resolution) ((dmStackDerivedPullback g.left T.theory.hM hQ.1).obj
          (DerivedCategory.Q.obj T.theory.pot.resolution))))
      (s₁ s₀ : ℕ) (_ : BehrendFantechiConeWitness (E := E') hQ hD q s₁ s₀)
      (_ : (n₁ : ℤ) - 3 + ((n₂ : ℤ) - 3) + (s₀ : ℤ) - s₁ = OneNodeCut.dim Y β₁ β₂ n₁ n₂)
      (ε₁ : Cell(Q.X, schemeStack Y.over.left; f.vcomp t₁, u))
      (ε₂ : Cell(Q.X, schemeStack Y.over.left; f.vcomp t₂, u))
      (d₁ : Cell(P.X, schemeStack (Spec (CommRingCat.of ℂ)); t₁.vcomp s, p.left.vcomp D.toBase))
      (d₂ : Cell(P.X, schemeStack (Spec (CommRingCat.of ℂ)); t₂.vcomp s, p.left.vcomp D.toBase))
      (A : RelativeDmCotangentPresentation s) (Ω : Mod[schemeStack Y.over.left])
      (_ : SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing (schemeStack Y.over.left).toSchPseudofunctor)) Ω)
      (φ : (deg(schemeStack Y.over.left,0)).obj Ω ≅ A.cotangentObject (SDM Y.over.left) hS)
      (tri : CoincidenceTriangle hQ.1 hS E (DerivedCategory.Q.obj E'.resolution) t₁ t₂ s D.toBase
        f u ε₁ ε₂ d₁ d₂ A φ),
      ∀ dQ : Cell(Q.X, schemeStack (Spec (CommRingCat.of ℂ)); u.vcomp s, q.left.vcomp D.toBase),
        single(u,(SDM Y.over.left),hQ.1,0,Ω) ≫ (tri.ω₂ ≫ tri.j) ≫ E'.morphism =
          (dmStackDerivedPullback u (SDM Y.over.left) hQ.1).map φ.hom ≫
            (RelativeDmCotangentDescent (SDM Y.over.left) hQ.1 hS hD.1 s q.left u D.toBase dQ A
              E'.presentation).val := by
  intro Q f u hQ s t₁ t₂ q
  refine Classical.byContradiction fun goal => ?_
  obtain ⟨T, r₁, r₀, W₀, hd₀, -⟩ := PrestableTheory.exists_virtualClass Y k β
    (stableMapDMRealization_dm Y k β)
  obtain ⟨e₁, e₂, i₀, hi₀⟩ := hE.exists_sum
  obtain ⟨at₀, hat⟩ := hE.atlas
  obtain ⟨γ, N, c, F, etale, mL, mR, m, ⟨vL⟩, ⟨vR⟩⟩ := exists_gluedCurves hβ hP x y xy T₁ T₂ T hD.1
    a₁ a₂ hE.cartesian p e₁ e₂ test i hi hv₁ hv₂ g G
  obtain ⟨ε₁⟩ := diagonal_cells test i hi (pullback.fst Y.over.hom Y.over.hom) (pullback.lift_fst _ _ _)
  obtain ⟨ε₂⟩ := diagonal_cells test i hi (pullback.snd Y.over.hom Y.over.hom) (pullback.lift_snd _ _ _)
  obtain ⟨d₁⟩ := base_cell test p (pullback.fst Y.over.hom Y.over.hom) rfl
  obtain ⟨d₂⟩ := base_cell test p (pullback.snd Y.over.hom Y.over.hom) pullback.condition.symm
  have hp : IsRepresentableWith (fun _ _ _ => True) p.left :=
    prestableProduct_representable x.left y.left xy p.left hP.1 hD.1
      (pulledProjection_faithful T₁.p T₁.q p.left x.left a₁.left e₁ N.s N.sectionL T₁.theory.hρ)
      (pulledProjection_faithful T₂.p T₂.q p.left y.left a₂.left e₂ N.t N.sectionR T₂.theory.hρ)
  have hf : IsRepresentableWith (fun _ _ _ => True) (StackOver.twoFibreProductFst test i).left := by
    apply isRepresentableWith_of_faithful _ hQ.1 hP.1.isAlgebraicStack
    intro V
    constructor
    intro z z' μ ν h
    apply CategoricalPullback.hom_ext
    · exact h
    · exact Stack.schemeStack_hom_subsingleton (T := Y.scheme) ⟨V⟩ _ _ _ _
  obtain ⟨E', ζ, W, A, Ω, hΩ, φ, tri, htri⟩ := exists_gluedTheory_of_curves hQ hP hD x y γ p
    (StackOver.twoFibreProductFst test i) g hp hf e₁ e₂ c F etale mL mR m E at₀ hat i₀ hi₀ W₀.geometry.ranks hS u
    vL vR ε₁ ε₂ d₁ d₂
  exact goal ⟨T, E', ζ, r₁, r₀, W, glued_dim hβ hd₀, ε₁, ε₂, d₁, d₂, A, Ω, hΩ, φ, tri, htri⟩

end HodgeAtoms
