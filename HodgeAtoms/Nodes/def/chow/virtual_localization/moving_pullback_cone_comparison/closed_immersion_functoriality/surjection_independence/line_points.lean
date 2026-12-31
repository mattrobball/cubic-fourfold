module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_product.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.line_coordinate
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.marked_fibre
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_geometry.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.line_points.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.co_grothendieck_hom_is_iso_of_components
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso

/-!
# Test points of the product of a stack with the line
-/

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {K : Type} [Field K]

/-- The second-projection scheme map of a test point of `Y × A¹`, transported to the
scheme stack of `A¹`. -/
private noncomputable def lineCoordMap {Y : StackOver (Spec (CommRingCat.of K))}
    (z : (arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor.CoGrothendieck) :
    z.base ⟶ arrowHomotopyA1 K :=
  (((map ((arrowHomotopyProdSnd (K := K) Y).left.vcomp
    (eqToHom (congrArg StackInGroupoids.toSchPseudofunctor
      arrowHomotopyA1Stack_X)))).obj z).fiber.down.as)

/-- **Test points of `Y × A¹`.** There is a function `τ z` on the scheme of each test point `z` of
`Y × A¹`, its line coordinate, such that test points of `Y × A¹` are the test points of `Y` with a
function: arrows are the arrows of `Y` which carry one function to the other, and every pair occurs.
Maps over the line preserve the coordinate, which is `0` over the point `0` and `1` over the point `1`. -/
theorem exists_lineCoordinate_points :
    ∃ τ : ∀ {Y : StackOver (Spec (CommRingCat.of K))}
        (z : (arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor.CoGrothendieck), Γ(z.base, ⊤),
      (∀ {Y : StackOver (Spec (CommRingCat.of K))}
        {z' z : (arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor.CoGrothendieck} (f : z' ⟶ z),
        τ z' = (Scheme.Hom.appTop f.base) (τ z)) ∧
      (∀ {Y : StackOver (Spec (CommRingCat.of K))}
        {z' z : (arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor.CoGrothendieck}
        (β : (map (arrowHomotopyProdFst (K := K) Y).left).obj z' ⟶
          (map (arrowHomotopyProdFst (K := K) Y).left).obj z),
        τ z' = (Scheme.Hom.appTop (show z'.base ⟶ z.base from β.base)) (τ z) →
        ∃! f : z' ⟶ z, (map (arrowHomotopyProdFst (K := K) Y).left).map f = β) ∧
      (∀ {Y : StackOver (Spec (CommRingCat.of K))} (y : Y.X.toSchPseudofunctor.CoGrothendieck)
        (t : Γ(y.base, ⊤)), ∃ (x : (arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor.obj
            ⟨Opposite.op y.base⟩)
          (i : (map (arrowHomotopyProdFst (K := K) Y).left).obj ⟨y.base, x⟩ ⟶ y),
        i.base = 𝟙 y.base ∧ τ (⟨y.base, x⟩ :
          (arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor.CoGrothendieck) = t) ∧
      (∀ {Y Y' : StackOver (Spec (CommRingCat.of K))}
        (H : StackOver.Hom (arrowHomotopyProdA1 (K := K) Y) (arrowHomotopyProdA1 (K := K) Y')),
        Nonempty ((H.left ≫ (arrowHomotopyProdSnd (K := K) Y').left :
          (arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor ⟶ _) ≅
            (arrowHomotopyProdSnd (K := K) Y).left) →
        ∀ z : (arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor.CoGrothendieck,
          τ ((map H.left).obj z) = τ z) ∧
      (∀ {Q Y : StackOver (Spec (CommRingCat.of K))}
        (g : StackOver.Hom Q (arrowHomotopyProdA1 (K := K) Y))
        (p : StackOver.Hom Q (arrowHomotopyPtStack (K := K))),
        Nonempty ((g.left ≫ (arrowHomotopyProdSnd (K := K) Y).left :
          Q.X.toSchPseudofunctor ⟶ _) ≅
          p.left ≫ (arrowHomotopyPt0A1Stack (K := K)).left) →
        ∀ q : Q.X.toSchPseudofunctor.CoGrothendieck, τ ((map g.left).obj q) = 0) ∧
      (∀ {Q Y : StackOver (Spec (CommRingCat.of K))}
        (g : StackOver.Hom Q (arrowHomotopyProdA1 (K := K) Y))
        (p : StackOver.Hom Q (arrowHomotopyPtStack (K := K))),
        Nonempty ((g.left ≫ (arrowHomotopyProdSnd (K := K) Y).left :
          Q.X.toSchPseudofunctor ⟶ _) ≅
          p.left ≫ (arrowHomotopyPt1A1Stack (K := K)).left) →
        ∀ q : Q.X.toSchPseudofunctor.CoGrothendieck, τ ((map g.left).obj q) = 1) := by
  have map_base : ∀ {X Y : StackInGroupoids.{0}} (F : StackInGroupoids.Hom X Y)
      {w₁ w₂ : X.toSchPseudofunctor.CoGrothendieck} (f : w₁ ⟶ w₂),
      ((map F).map f).base = f.base := by
    intro X Y F w₁ w₂ f
    rfl
  have base_comp : ∀ {X : StackInGroupoids.{0}}
      {w₁ w₂ w₃ : X.toSchPseudofunctor.CoGrothendieck} (f : w₁ ⟶ w₂) (g : w₂ ⟶ w₃),
      (f ≫ g).base = f.base ≫ g.base := by
    intro X w₁ w₂ w₃ f g
    rfl

  have cm_arrow : ∀ {Y : StackOver (Spec (CommRingCat.of K))}
      {z' z : (arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor.CoGrothendieck} (f : z' ⟶ z),
      lineCoordMap z' = f.base ≫ lineCoordMap z := by
    intro Y z' z f
    exact (schemeStack_arrow_base
      ((map ((arrowHomotopyProdSnd (K := K) Y).left.vcomp
        (eqToHom (congrArg StackInGroupoids.toSchPseudofunctor
          arrowHomotopyA1Stack_X)))).map f)).symm
  have cm_str : ∀ {Y : StackOver (Spec (CommRingCat.of K))}
      (z : (arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor.CoGrothendieck),
      lineCoordMap z ≫ arrowHomotopyA1Struct K =
        (((map Y.toBase).obj
          ((map (arrowHomotopyProdFst (K := K) Y).left).obj z)).fiber.down.as) := by
    intro Y z
    obtain ⟨N, hN, -, -⟩ := (arrowHomotopyProd_isTwoCartesian (K := K) Y).exists_vertical_fibre_lifts
    have h := schemeStack_arrow_base (N.hom.app z)
    have h2 : (((map (arrowHomotopyA1Stack (K := K)).toBase).obj
        ((map (arrowHomotopyProdSnd (K := K) Y).left).obj z)).fiber.down.as) =
        (((map Y.toBase).obj
          ((map (arrowHomotopyProdFst (K := K) Y).left).obj z)).fiber.down.as) := by
      rw [hN z] at h
      exact (Category.id_comp _).symm.trans h
    have h4 := lineCoord_toBase (arrowHomotopyProdSnd (K := K) Y).left z
    show (((map ((arrowHomotopyProdSnd (K := K) Y).left.vcomp
        (eqToHom (congrArg StackInGroupoids.toSchPseudofunctor
          arrowHomotopyA1Stack_X)))).obj z).fiber.down.as) ≫
        arrowHomotopyA1Struct K = _
    rw [h4, h2]
  have appTop_eq : ∀ {V W : Scheme} (f : V ⟶ W) (s : Γ(W, ⊤)),
      (Scheme.Hom.appTop f) s = (Scheme.Γ.map f.op) s := by
    intro V W f s
    rfl
  have pullback_cm : ∀ {V W : Scheme} (f : V ⟶ W) (g : W ⟶ arrowHomotopyA1 K),
      (Scheme.Γ.map (f ≫ g).op) arrowHomotopyCoordinateSection =
        (Scheme.Γ.map f.op) ((Scheme.Γ.map g.op) arrowHomotopyCoordinateSection) := by
    intro V W f g
    simp [op_comp]
  have exists_map : ∀ {V : Scheme} (str : V ⟶ Spec (CommRingCat.of K)) (t : Γ(V, ⊤)),
      ∃ φ : V ⟶ arrowHomotopyA1 K,
        (Scheme.Γ.map φ.op) arrowHomotopyCoordinateSection = t ∧
          φ ≫ arrowHomotopyA1Struct K = str :=
    fun str t => lineCoord_exists_map str t
  have eq_map : ∀ {V W : Scheme} (b : V ⟶ W) (ψ : V ⟶ arrowHomotopyA1 K)
      (φ : W ⟶ arrowHomotopyA1 K),
      ψ ≫ arrowHomotopyA1Struct K = (b ≫ φ) ≫ arrowHomotopyA1Struct K →
      (Scheme.Γ.map ψ.op) arrowHomotopyCoordinateSection =
        (Scheme.Γ.map b.op) ((Scheme.Γ.map φ.op) arrowHomotopyCoordinateSection) →
      ψ = b ≫ φ :=
    fun b ψ φ => lineCoord_eq_map b ψ φ
  have pt_cm0 : ∀ {Q : StackOver (Spec (CommRingCat.of K))}
      (p : StackOver.Hom Q (arrowHomotopyPtStack (K := K)))
      (q : Q.X.toSchPseudofunctor.CoGrothendieck),
      (((map ((arrowHomotopyPt0A1Stack (K := K)).left.vcomp
        (eqToHom (congrArg StackInGroupoids.toSchPseudofunctor
          arrowHomotopyA1Stack_X)))).obj ((map p.left).obj q)).fiber.down.as) =
        (((Pseudofunctor.CoGrothendieck.map (eqToHom (congrArg StackInGroupoids.toSchPseudofunctor (arrowHomotopyPtStack_X (K := K))))).obj ((map p.left).obj q)).fiber.down.as) ≫
          arrowHomotopyPt0A1 (K := K) :=
    fun p q => lineCoord_pt0 ((map p.left).obj q)
  have pt_cm1 : ∀ {Q : StackOver (Spec (CommRingCat.of K))}
      (p : StackOver.Hom Q (arrowHomotopyPtStack (K := K)))
      (q : Q.X.toSchPseudofunctor.CoGrothendieck),
      (((map ((arrowHomotopyPt1A1Stack (K := K)).left.vcomp
        (eqToHom (congrArg StackInGroupoids.toSchPseudofunctor
          arrowHomotopyA1Stack_X)))).obj ((map p.left).obj q)).fiber.down.as) =
        (((Pseudofunctor.CoGrothendieck.map (eqToHom (congrArg StackInGroupoids.toSchPseudofunctor (arrowHomotopyPtStack_X (K := K))))).obj ((map p.left).obj q)).fiber.down.as) ≫
          arrowHomotopyPt1A1 (K := K) :=
    fun p q => lineCoord_pt1 ((map p.left).obj q)
  have vert_inj : ∀ {Y : StackOver (Spec (CommRingCat.of K))} {V : Scheme.{0}}
      {x y : (arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor.obj ⟨Opposite.op V⟩}
      {φ ψ : x ⟶ y},
      (((arrowHomotopyProdFst (K := K) Y).left.app ⟨Opposite.op V⟩).toFunctor.map φ =
        (((arrowHomotopyProdFst (K := K) Y).left.app ⟨Opposite.op V⟩).toFunctor.map ψ)) →
      (((arrowHomotopyProdSnd (K := K) Y).left.app ⟨Opposite.op V⟩).toFunctor.map φ =
        (((arrowHomotopyProdSnd (K := K) Y).left.app ⟨Opposite.op V⟩).toFunctor.map ψ)) →
      φ = ψ := by
    intro Y V x y φ ψ h1 h2
    obtain ⟨cell, hcell⟩ := (arrowHomotopyProd_isTwoCartesian (K := K) Y).exists_lift_isEquivalence
    let L := ((TauCeti.Stack.twoFiberProduct.lift Y.toBase
      (arrowHomotopyA1Stack (K := K)).toBase (arrowHomotopyProdFst (K := K) Y).left
      (arrowHomotopyProdSnd (K := K) Y).left cell).app ⟨Opposite.op V⟩).toFunctor
    haveI : L.IsEquivalence := hcell (Opposite.op V)
    apply L.map_injective
    apply Limits.CategoricalPullback.Hom.ext
    · exact h1
    · exact h2
  refine ⟨fun {Y} z => (Scheme.Γ.map (lineCoordMap z).op) arrowHomotopyCoordinateSection,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- restriction along arrows of test points
    intro Y z' z f
    dsimp only
    rw [appTop_eq, cm_arrow f]
    exact pullback_cm f.base (lineCoordMap z)
  · -- arrows are the arrows of `Y` carrying one coordinate to the other
    intro Y z' z β hτ
    obtain ⟨N, hN, -, hun⟩ :=
      (arrowHomotopyProd_isTwoCartesian (K := K) Y).exists_vertical_fibre_lifts
    let zb : (arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor.CoGrothendieck :=
      ⟨z'.base,
        ((arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor.map
          β.base.op.toLoc).toFunctor.obj z.fiber⟩
    let can : zb ⟶ z := ⟨β.base, 𝟙 _⟩
    have cz_eq : lineCoordMap z' = β.base ≫ lineCoordMap z := by
      apply eq_map β.base (lineCoordMap z') (lineCoordMap z)
      · rw [cm_str z', Category.assoc, cm_str z]
        exact (schemeStack_arrow_base ((map Y.toBase).map β)).symm
      · dsimp only at hτ
        rw [appTop_eq] at hτ
        exact hτ
    obtain ⟨a, ha1, ha2⟩ := StackBigFlatSite.factor_over Y.X.toSchPseudofunctor
      Y.X.isGroupoid β ((map (arrowHomotopyProdFst (K := K) Y).left).map can)
      (𝟙 z'.base) (by rw [map_base]; exact Category.id_comp _)
    obtain ⟨bsA, hbsAbase⟩ := lineCoord_a1_arrow_exists
      (x := (map (arrowHomotopyProdSnd (K := K) Y).left).obj z')
      (y := (map (arrowHomotopyProdSnd (K := K) Y).left).obj z) β.base cz_eq
    obtain ⟨bs, hbs1, -⟩ := StackBigFlatSite.factor_over
      (arrowHomotopyA1Stack (K := K)).X.toSchPseudofunctor
      (arrowHomotopyA1Stack (K := K)).X.isGroupoid bsA
      ((map (arrowHomotopyProdSnd (K := K) Y).left).map can) (𝟙 z'.base)
      ((Category.id_comp _).trans hbsAbase.symm)
    have hbs : bs.base = 𝟙 z'.base := hbs1
    obtain ⟨fv, hfv1, hfv2⟩ := hun z'.base z'.fiber zb.fiber a bs ha1 hbs (by
      apply schemeStack_arrow_ext
      simp [map_base, base_comp, ha1, hbs, hN])
    refine ⟨fv ≫ can, ?_, ?_⟩
    · dsimp only
      rw [Functor.map_comp, hfv2]
      exact ha2
    · intro f' hf'
      have hf'base : f'.base = β.base := congrArg (fun g => g.base) hf'
      obtain ⟨v', hv'1, hv'2⟩ := StackBigFlatSite.factor_over
        (arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor
        (arrowHomotopyProdA1 (K := K) Y).X.isGroupoid f' can
        (𝟙 z'.base) (by rw [Category.id_comp]; exact hf'base.symm)
      have hfstv : (map (arrowHomotopyProdFst (K := K) Y).left).map v' = a := by
        apply eq_of_comp_eq_of_base_eq Y.X.toSchPseudofunctor Y.X.isGroupoid
          ((map (arrowHomotopyProdFst (K := K) Y).left).map v') a
          ((map (arrowHomotopyProdFst (K := K) Y).left).map can)
        · show v'.base = a.base
          rw [hv'1, ha1]
        · simp only [← Functor.map_comp]
          rw [hv'2, hf', ha2]
      have hsndv : (map (arrowHomotopyProdSnd (K := K) Y).left).map v' = bs := by
        apply lineCoord_a1_arrow_ext
        show v'.base = bs.base
        rw [hv'1, hbs1]
      have hsndf : (map (arrowHomotopyProdSnd (K := K) Y).left).map fv = bs := by
        apply lineCoord_a1_arrow_ext
        show fv.base = bs.base
        rw [hfv1, hbs1]
      obtain ⟨φ1, hφ1⟩ := exists_ι_map_of_base_eq_id v' hv'1
      obtain ⟨φ2, hφ2⟩ := exists_ι_map_of_base_eq_id fv hfv1
      have hφ : φ1 = φ2 := by
        apply vert_inj
        · apply (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful
            (F := Y.X.toSchPseudofunctor) z'.base).map_injective
          calc (Pseudofunctor.CoGrothendieck.ι Y.X.toSchPseudofunctor z'.base).map
                (((arrowHomotopyProdFst (K := K) Y).left.app
                  ⟨Opposite.op z'.base⟩).toFunctor.map φ1)
              = (map (arrowHomotopyProdFst (K := K) Y).left).map
                ((Pseudofunctor.CoGrothendieck.ι
                  (arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor
                  z'.base).map φ1) :=
                (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι
                  (arrowHomotopyProdFst (K := K) Y).left z'.base φ1).symm
            _ = a := by rw [hφ1, hfstv]
            _ = (Pseudofunctor.CoGrothendieck.ι Y.X.toSchPseudofunctor z'.base).map
                (((arrowHomotopyProdFst (K := K) Y).left.app
                  ⟨Opposite.op z'.base⟩).toFunctor.map φ2) := by
                rw [← hfv2, ← hφ2]
                exact Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι
                  (arrowHomotopyProdFst (K := K) Y).left z'.base φ2
        · apply (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful
            (F := (arrowHomotopyA1Stack (K := K)).X.toSchPseudofunctor) z'.base).map_injective
          calc (Pseudofunctor.CoGrothendieck.ι
                (arrowHomotopyA1Stack (K := K)).X.toSchPseudofunctor z'.base).map
                (((arrowHomotopyProdSnd (K := K) Y).left.app
                  ⟨Opposite.op z'.base⟩).toFunctor.map φ1)
              = (map (arrowHomotopyProdSnd (K := K) Y).left).map
                ((Pseudofunctor.CoGrothendieck.ι
                  (arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor
                  z'.base).map φ1) :=
                (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι
                  (arrowHomotopyProdSnd (K := K) Y).left z'.base φ1).symm
            _ = bs := by rw [hφ1, hsndv]
            _ = (Pseudofunctor.CoGrothendieck.ι
                (arrowHomotopyA1Stack (K := K)).X.toSchPseudofunctor z'.base).map
                (((arrowHomotopyProdSnd (K := K) Y).left.app
                  ⟨Opposite.op z'.base⟩).toFunctor.map φ2) := by
                rw [← hsndf, ← hφ2]
                exact Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι
                  (arrowHomotopyProdSnd (K := K) Y).left z'.base φ2
      have hvf : v' = fv := by
        rw [← hφ1, ← hφ2, hφ]
        rfl
      rw [← hv'2, hvf]
  · -- every test point of `Y` with a function occurs
    intro Y y t
    obtain ⟨φ, hφτ, hφstr⟩ := exists_map
      (((map Y.toBase).obj y).fiber.down.as) t
    obtain ⟨x, a, ha, hcm⟩ := lineCoord_exists_point y φ hφstr
    haveI : IsIso a := by
      haveI : IsIso a.base := by
        rw [ha]
        infer_instance
      haveI : IsIso a.fiber := by
        haveI := Y.X.isGroupoid y.base
        infer_instance
      exact coGrothendieck_hom_isIso_of_components a
    refine ⟨x, (asIso a).inv, ?_, ?_⟩
    · have h := congrArg (fun g => g.base) (asIso a).hom_inv_id
      simp only [base_comp, CategoryTheory.asIso_hom] at h
      rw [ha] at h
      exact (Category.id_comp _).symm.trans h
    · show (Scheme.Γ.map
          (((map ((arrowHomotopyProdSnd (K := K) Y).left.vcomp
            (eqToHom (congrArg StackInGroupoids.toSchPseudofunctor
              arrowHomotopyA1Stack_X)))).obj ⟨y.base, x⟩).fiber.down.as).op)
          arrowHomotopyCoordinateSection = t
      rw [hcm]
      exact hφτ
  · -- maps over the line preserve the coordinate
    intro Y Y' H ⟨e⟩ z
    let N := coGrothendieckMapIso e
    have hαbase : (N.hom.app z).base = 𝟙 z.base := by
      show ((coGrothendieckMapIso e).hom.app z).base = 𝟙 z.base
      rw [coGrothendieckMapIso_hom_app]
      rfl
    have hα := schemeStack_arrow_base
      ((Pseudofunctor.CoGrothendieck.map (eqToHom (congrArg StackInGroupoids.toSchPseudofunctor (arrowHomotopyA1Stack_X (K := K))))).map (N.hom.app z))
    have hαbase' : ((Pseudofunctor.CoGrothendieck.map (eqToHom (congrArg StackInGroupoids.toSchPseudofunctor (arrowHomotopyA1Stack_X (K := K))))).map (N.hom.app z)).base = 𝟙 z.base := hαbase
    rw [hαbase'] at hα
    have hcm : lineCoordMap ((map H.left).obj z) = lineCoordMap z :=
      ((Category.id_comp _).symm.trans hα).symm
    dsimp only
    rw [hcm]
    rfl
  · -- the point `0`
    intro Q Y g p ⟨e⟩ q
    obtain ⟨N, hN⟩ := exists_iso_map_comp g.left (arrowHomotopyProdSnd (K := K) Y).left
      p.left (arrowHomotopyPt0A1Stack (K := K)).left e
    have hαbase : (N.hom.app q).base = 𝟙 q.base := by
      rw [hN q]
      rfl
    have hα := schemeStack_arrow_base
      ((Pseudofunctor.CoGrothendieck.map (eqToHom (congrArg StackInGroupoids.toSchPseudofunctor (arrowHomotopyA1Stack_X (K := K))))).map (N.hom.app q))
    have hαbase' : ((Pseudofunctor.CoGrothendieck.map (eqToHom (congrArg StackInGroupoids.toSchPseudofunctor (arrowHomotopyA1Stack_X (K := K))))).map (N.hom.app q)).base = 𝟙 q.base := hαbase
    rw [hαbase'] at hα
    have hcm : lineCoordMap ((map g.left).obj q) =
        (((Pseudofunctor.CoGrothendieck.map (eqToHom (congrArg StackInGroupoids.toSchPseudofunctor (arrowHomotopyPtStack_X (K := K))))).obj ((map p.left).obj q)).fiber.down.as) ≫
          arrowHomotopyPt0A1 (K := K) :=
      (((Category.id_comp _).symm.trans hα).symm.trans (pt_cm0 p q))
    dsimp only
    rw [hcm]
    rw [pullback_cm, arrowHomotopyCoordinateSection_pt0]
    exact map_zero _
  · -- the point `1`
    intro Q Y g p ⟨e⟩ q
    obtain ⟨N, hN⟩ := exists_iso_map_comp g.left (arrowHomotopyProdSnd (K := K) Y).left
      p.left (arrowHomotopyPt1A1Stack (K := K)).left e
    have hαbase : (N.hom.app q).base = 𝟙 q.base := by
      rw [hN q]
      rfl
    have hα := schemeStack_arrow_base
      ((Pseudofunctor.CoGrothendieck.map (eqToHom (congrArg StackInGroupoids.toSchPseudofunctor (arrowHomotopyA1Stack_X (K := K))))).map (N.hom.app q))
    have hαbase' : ((Pseudofunctor.CoGrothendieck.map (eqToHom (congrArg StackInGroupoids.toSchPseudofunctor (arrowHomotopyA1Stack_X (K := K))))).map (N.hom.app q)).base = 𝟙 q.base := hαbase
    rw [hαbase'] at hα
    have hcm : lineCoordMap ((map g.left).obj q) =
        (((Pseudofunctor.CoGrothendieck.map (eqToHom (congrArg StackInGroupoids.toSchPseudofunctor (arrowHomotopyPtStack_X (K := K))))).obj ((map p.left).obj q)).fiber.down.as) ≫
          arrowHomotopyPt1A1 (K := K) :=
      (((Category.id_comp _).symm.trans hα).symm.trans (pt_cm1 p q))
    dsimp only
    rw [hcm]
    rw [pullback_cm, arrowHomotopyCoordinateSection_pt1]
    exact map_one _

end HodgeAtoms.Stack
