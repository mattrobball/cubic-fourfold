module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_cotangent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_two_term_presentation
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.marked_image_covering
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.marked_slice_base
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.pulled_triangle
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.smooth_base_image
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.smooth_base_cone
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.change_base_square
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.f_side_presentation
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullback_preserves_finiteLocallyFree

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Pretriangulated
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks CategoryTheory.uliftCategory
  MarkedConeSlice.hFl MarkedConeSlice.hAb

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

set_option quotPrecheck false
local notation "sl(" Z ")" => StackOver.ofSlice (MarkedConeSlice.F Z) (MarkedConeSlice.hF Z)
  (MarkedConeSlice.hStk Z)
local notation "ringF(" Z ")" => @StackBigFlatSite.structureSheafAsSmall.{0,1,1} _ (MarkedConeSlice.F Z) (fun T => (MarkedConeSlice.hF Z) (op T)) (MarkedConeSlice.site Z)
local notation "mods(" Z ")" => SheafOfModules.{1} (ringCatSheaf ringF(Z))
local notation "pt(" Z ")" => Pseudofunctor.CoGrothendieck.map (MarkedConeSlice.e Z).inv ⋙
  sliceExtensionTotalComparison (MarkedConeSlice.F Z) ⋙
  (AsSmall.up : _ ⥤ AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck)
local notation "topos(" Z ")" => bigFlatToSmallEtaleRingedTopos (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
local notation "du(" Z ")" => (DmStackDualComplex (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
  topos(Z) (HodgeAtoms.derivedSheafMonoidalClosedData ringF(Z)))
local notation "dx(" Z "," h ")" => ((dmStackDerivedPullback (MarkedConeSlice.e Z).hom
  (h).1 (MarkedConeSlice.hM Z).1).op ⋙ du(Z))
local notation "cot(" A "," h "," g ")" => (RelativeDmCotangentPresentation.cotangentObject (h).1 (g).1 A)
local notation "hOne(" Z ")" => DerivedCategory.homologyFunctor (mods(Z)) 1
local notation "Jf(" Z ")" => (AsSmall.down : AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck ⥤ _).inducedTopology
  (@StackBigFlatSite.siteTopology _ _ (fun T => (MarkedConeSlice.hF Z) (op T)) (MarkedConeSlice.site Z))
local notation "ab(" Z ")" => (SheafOfModules.toSheaf (ringCatSheaf ringF(Z)) : (mods(Z)) ⥤ Sheaf Jf(Z) AddCommGrpCat.{1})

local notation "et(" X "," N ")" => (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
  (stackFiniteLocallyFree_toEtale N)

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option backward.isDefEq.respectTransparency false in
/-- Let `q : X ⟶ B` be the composite of `p : X ⟶ B'` with a map `B' ⟶ B` which keeps smooth charts smooth, let
`V → K₂ → K₃ → V[1]` be a distinguished triangle such that the dual of `V` has no first cohomology on a slice of `X`, and let `K₂` and `K₃` map to the cotangent complexes of `q` and `p`, compatibly with the
triangle. On this slice, a section of the first cohomology of the dual of `K₃` is locally an image of a class of the
intrinsic normal cone of `p` exactly when its image for `K₂` is locally an image of a class of the intrinsic normal cone
of `q`. -/
theorem markedLocally_changeBase {k : Type} [Field k] {X B' B : StackOver (Spec (CommRingCat.of k))} {b b' : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB' : SmoothAlgebraicStackOfDimension B' b')
    (hB : SmoothAlgebraicStackOfDimension B b) (p : StackOver.Hom X B') (q : StackOver.Hom X B) (π : StackOver.Hom B' B)
    (hπ : ∀ (P : Scheme.{0}) (t : (schemeStack P).toSchPseudofunctor ⟶ B'.X.toSchPseudofunctor),
      IsRepresentableWith (HoldsViaSome @Smooth) t → IsRepresentableWith (HoldsViaSome @Smooth) (t ≫ π.left))
    (e : ((𝟙 _ : X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≫ q.left :
      X.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ p.left ≫ π.left)
    (A : RelativeDmCotangentPresentation q.left) (A' : RelativeDmCotangentPresentation p.left)
    (Z : MarkedConeSlice X) (R R') (hR : IsMarkedCotangentImage hX hB q A Z R)
    (hR' : IsMarkedCotangentImage hX hB' p A' Z R')
    {V K₂ K₃ : DerivedCategory (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)))}
    {u : V ⟶ K₂} {x₀ : K₂ ⟶ K₃}
    {w : K₃ ⟶ V⟦(1 : ℤ)⟧}
    (hz : IsZero ((hOne(Z)).obj ((dx(Z,hX)).obj (op V))))
    (φ : K₂ ⟶ cot(A,hX,hB)) (φ' : K₃ ⟶ cot(A',hX,hB'))
    (δ : cot(A',hX,hB') ⟶ V⟦(1 : ℤ)⟧)
    (h₁ : Triangle.mk u x₀ w ∈ distTriang _)
    (h₂ : Triangle.mk (u ≫ φ) ((dmDerivedPullbackIdentityIso X.X hX.1).inv.app cot(A,hX,hB) ≫
      (RelativeDmCotangentDescent hX.1 hX.1 hB.1 hB'.1 q.left p.left (𝟙 _) π.left e A A').val) δ ∈ distTriang _)
    (sq : x₀ ≫ φ' = φ ≫ (dmDerivedPullbackIdentityIso X.X hX.1).inv.app cot(A,hX,hB) ≫
      (RelativeDmCotangentDescent hX.1 hX.1 hB.1 hB'.1 q.left p.left (𝟙 _) π.left e A A').val)
    (hw : φ' ≫ δ = w)
    (P : GlobalTwoTermPresentation X.X hX.1 K₂) {N₀ N₁ : StackFiniteLocallyFreeModule X.X} (d : N₀.carrier ⟶ N₁.carrier)
    (b₀ : et(X.X,N₀) ≅ P.zero.dual) (b₁ : et(X.X,N₁) ≅ P.neg.dual)
    (hb : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).map (stackFiniteLocallyFree_toEtaleMap d) ≫
        b₁.hom = b₀.hom ≫ (MonoidalClosed.pre P.differential).app
          (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))))
    (inj : ∀ (T : RelativeDmCotangentPresentation (X := (sl(Z)).X) (S := B.X) (Z.e.hom ≫ q.left))
        (W : AsSmall.{1} Z.F.CoGrothendieck),
      Function.Injective (((DerivedCategory.homologyFunctor (Sheaf Jf(Z) AddCommGrpCat.{1}) 1).map
        ((ab(Z)).mapDerivedCategory.map ((du(Z)).map
          ((dmStackDerivedPullback Z.e.hom hX.1 Z.hM.1).map φ ≫ (RelativeDmCotangentDescent hX.1 Z.hM.1 hB.1 hB.1 q.left (Z.e.hom ≫ q.left) Z.e.hom
            (𝟙 B.X.toSchPseudofunctor)
            (Bicategory.rightUnitor (a := (sl(Z)).X.toSchPseudofunctor)
              (b := B.X.toSchPseudofunctor) (Z.e.hom ≫ q.left)).symm A T).val).op))).hom.app (op W)))
    (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (s : ((hOne(Z)).obj ((dx(Z,hX)).obj (op K₃))).val.obj (op ((pt(Z)).obj x))) :
    markedLocally Z ((dx(Z,hX)).obj (op K₃)) (fun y n => ∃ l, R' y l ∧
        ((hOne(Z)).map ((dx(Z,hX)).map φ'.op)).val.app (op ((pt(Z)).obj y)) l = n) x s ↔
      markedLocally Z ((dx(Z,hX)).obj (op K₂)) (fun y n => ∃ l, R y l ∧
        ((hOne(Z)).map ((dx(Z,hX)).map φ.op)).val.app (op ((pt(Z)).obj y)) l = n) x
          (((hOne(Z)).map ((dx(Z,hX)).map x₀.op)).val.app (op ((pt(Z)).obj x)) s) := by
  let : ∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (Z.F.obj ⟨op T⟩) := fun T => Z.hF (op T)
  obtain ⟨a, T, M, incl, C, π₁, ι, act, Krep, rep, normal, hι, hC, hrep, h, hover, hN, hRm⟩ := hR.realizes
  obtain ⟨a', T', M', incl', C', π₁', ι', act', Krep', rep', normal', hι', hC', hrep', h', hover', hN', hRm'⟩ := hR'.realizes
  let v := dmStackDerivedPullback Z.e.hom hX.1 Z.hM.1
  let c := (RelativeDmCotangentDescent hX.1 Z.hM.1 hB.1 hB.1 q.left (Z.e.hom ≫ q.left) Z.e.hom
            (𝟙 B.X.toSchPseudofunctor)
            (Bicategory.rightUnitor (a := (sl(Z)).X.toSchPseudofunctor)
              (b := B.X.toSchPseudofunctor) (Z.e.hom ≫ q.left)).symm A T).val
  let c' := (RelativeDmCotangentDescent hX.1 Z.hM.1 hB'.1 hB'.1 p.left (Z.e.hom ≫ p.left) Z.e.hom
            (𝟙 B'.X.toSchPseudofunctor)
            (Bicategory.rightUnitor (a := (sl(Z)).X.toSchPseudofunctor)
              (b := B'.X.toSchPseudofunctor) (Z.e.hom ≫ p.left)).symm A' T').val
  have hid : ∀ Y : StackInGroupoids.{0}, StackInGroupoids.Hom.IsFiberwiseEquiv (X := Y) (Y := Y) (𝟙 Y.toSchPseudofunctor) :=
    fun Y => (StackInGroupoids.Hom.isFiberwiseEquiv_iff (X := Y) (Y := Y) _).2 fun S =>
      inferInstanceAs (𝟭 (Y.toSchPseudofunctor.obj ⟨op S⟩)).IsEquivalence
  have ic : IsIso c := isIso_relativeDmCotangentDescent_of_equiv hX.1 Z.hM.1 hB.1 hB.1 q.left _ Z.e.hom Z.isFiberwiseEquiv
    (𝟙 B.X.toSchPseudofunctor) (hid B.X) _ A T
  have ic' : IsIso c' := isIso_relativeDmCotangentDescent_of_equiv hX.1 Z.hM.1 hB'.1 hB'.1 p.left _ Z.e.hom Z.isFiberwiseEquiv
    (𝟙 B'.X.toSchPseudofunctor) (hid B'.X) _ A' T'
  have hm := relativeDmCotangentDescent_changeBase_square hX.1 Z.hM.1 hB.1 hB'.1 q.left p.left π.left e Z.e.hom A A' T T'
  obtain ⟨⟨_, _⟩, -⟩ := dmStackDerivedPullback_isTriangulated_isLE Z.e.hom hX.1 Z.hM.1
  obtain ⟨w₁, δ₀, t₁, hδ₀, sq₁, t₂⟩ := HodgeAtoms.exists_pulled_triangle v h₁ h₂ sq hw c c' _ hm
  let Pz : GlobalTwoTermPresentation (sl(Z)).X Z.hM.1 (v.obj K₂) :=
    { neg := _
      zero := _
      differential := (Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor)
        (structureSheafCommRing (sl(Z)).X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism Z.e.hom hX.1 Z.hM.1)).map P.differential
      neg_locallyFree := modulePullback_preserves_isFiniteLocallyFree _ P.neg_locallyFree
      zero_locallyFree := modulePullback_preserves_isFiniteLocallyFree _ P.zero_locallyFree
      iso := pullbackPresentationIso Z.e.hom hX.1 Z.hM.1 P }
  obtain ⟨over⟩ := overSchemes_comp Z.F ι normal.functor
    (totalComparison_over_schemes Z.F Z.hF Z.hStk normal.functor M.projection hover)
  obtain ⟨over'⟩ := overSchemes_comp Z.F ι' normal'.functor
    (totalComparison_over_schemes Z.F Z.hF Z.hStk normal'.functor M'.projection hover')
  have key := coneImage_iff_changeBase Z.F Z.hF Z.hStk Z.site hB.1 hB'.1 (Z.e.hom ≫ q.left) (Z.e.hom ≫ p.left) π.left hπ
    (restrictBaseCell Z.e.hom q.left p.left π.left e) Z.hM.1 a a' T T' (fun S t => ((Z.baseChange p hB'.1).1 S t).2)
    _ t₁ hz (v.map φ ≫ c) (v.map φ' ≫ c') δ₀ hδ₀ sq₁ _ t₂ Pz (inj T)
    (stackFiniteLocallyFree_pullbackMap Z.e.hom d) (dualTermIso hX.1 Z.hM.1 Z.e.hom N₀ P.zero P.zero_locallyFree b₀)
    (dualTermIso hX.1 Z.hM.1 Z.e.hom N₁ P.neg P.neg_locallyFree b₁)
    (dualTermIso_compatibility hX.1 Z.hM.1 Z.e.hom d P.zero_locallyFree P.neg_locallyFree P.differential b₀ b₁ hb)
    hrep hrep' normal normal' hover hover' h h' hι hι' hC hC' hN hN' ((pt(Z)).obj x) s
  have left := markedImage_covering Z ((du(Z)).map c'.op) ((dx(Z,hX)).map φ'.op) ((du(Z)).map (v.map φ' ≫ c').op)
    ((du(Z)).map_comp c'.op (v.map φ').op).symm hN' (Pseudofunctor.CoGrothendieck.map ι' ⋙ normal'.functor) ⟨over'⟩ R' hRm' x s
  have right := markedImage_covering Z ((du(Z)).map c.op) ((dx(Z,hX)).map φ.op) ((du(Z)).map (v.map φ ≫ c).op)
    ((du(Z)).map_comp c.op (v.map φ).op).symm hN (Pseudofunctor.CoGrothendieck.map ι ⋙ normal.functor) ⟨over⟩ R hRm x
    (((hOne(Z)).map ((dx(Z,hX)).map x₀.op)).val.app (op ((pt(Z)).obj x)) s)
  exact left.trans (key.trans right.symm)

end HodgeAtoms.Stack
