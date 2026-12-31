module

public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_test_pullback_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback_sections_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.total_stack_presheaf_base_change_map

/-!
The base-change morphism of stack projective bundles, built from the isomorphism of their
section presheaves: it is 2-Cartesian over the base change, and it sends the section of each
test point to the section of the pulled-back point composed with the projective-bundle map of the
comparison isomorphism.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


/-- The isomorphism of presheaves of projective-bundle sections induced by base change,
as explicit data shared by the pointwise line identification and the base-change package. -/
private noncomputable def projectiveBundlePullback_sectionsIso
    {S : Scheme.{u}} {Y Y' : StackOver S}
    (hY : IsDeligneMumford Y.X) (hY' : IsDeligneMumford Y'.X)
    (g : StackOver.Hom Y' Y) (F : StackFiniteLocallyFreeModule Y.X) {r : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (φF : ∀ x : Y.X.toSchPseudofunctor.CoGrothendieck,
      projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F r hF) (projectiveBundlePoint x) ≅
        F.pullback x)
    (ψG : ∀ y : Y'.X.toSchPseudofunctor.CoGrothendieck,
      projectiveBundleTestModule hY'
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g.left F))
        (stackFiniteLocallyFree_toEtale_hasRank hY' (stackFiniteLocallyFree_pullback g.left F) r
          (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t))
        (projectiveBundlePoint y) ≅ (stackFiniteLocallyFree_pullback g.left F).pullback y)
    (hφF : ∀ {x' x : Y.X.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x),
      stackProjNativeComparison Y.X hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F r hF) a ≪≫ φF x' =
        (FiniteLocallyFreeSheaf.pullback a.base).mapIso (φF x) ≪≫
          stackFiniteLocallyFree_trans F a)
    (hψG : ∀ {y' y : Y'.X.toSchPseudofunctor.CoGrothendieck} (a : y' ⟶ y),
      stackProjNativeComparison Y'.X hY'
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g.left F))
        (stackFiniteLocallyFree_toEtale_hasRank hY' (stackFiniteLocallyFree_pullback g.left F) r
          (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t)) a ≪≫ ψG y' =
        (FiniteLocallyFreeSheaf.pullback a.base).mapIso (ψG y) ≪≫
          stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback g.left F) a) :
    stackProjectiveBundleSections hY'
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g.left F))
        (stackFiniteLocallyFree_toEtale_hasRank hY' (stackFiniteLocallyFree_pullback g.left F) r
          (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t)) ≅
      (Pseudofunctor.CoGrothendieck.map g.left).op ⋙
        stackProjectiveBundleSections hY (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY F r hF) :=
  cartesianSchemeSections_isoOfPointwise
    (B := Pseudofunctor.CoGrothendieck.forget Y.X.toSchPseudofunctor)
    (Pseudofunctor.CoGrothendieck.map g.left)
    (projectiveBundleTestπ hY'
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g.left F))
      (stackFiniteLocallyFree_toEtale_hasRank hY' (stackFiniteLocallyFree_pullback g.left F) r
        (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t)))
    (projectiveBundleTestπ hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F r hF))
    (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY'
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g.left F))
      (stackFiniteLocallyFree_toEtale_hasRank hY' (stackFiniteLocallyFree_pullback g.left F) r
        (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t)) a)
    (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F r hF) a)
    (fun y => (projectiveBundleTestPullbackPoint g.left hY' hY
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g.left F))
      (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY' (stackFiniteLocallyFree_pullback g.left F) r
        (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t))
      (stackFiniteLocallyFree_toEtale_hasRank hY F r hF) y
        (ψG y ≪≫ (φF ((Pseudofunctor.CoGrothendieck.map g.left).obj y)).symm)).val)
    (fun y => (projectiveBundleTestPullbackPoint g.left hY' hY
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g.left F))
      (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY' (stackFiniteLocallyFree_pullback g.left F) r
        (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t))
      (stackFiniteLocallyFree_toEtale_hasRank hY F r hF) y
        (ψG y ≪≫ (φF ((Pseudofunctor.CoGrothendieck.map g.left).obj y)).symm)).property)
    (fun a => projectiveBundleTestNativePullback_restriction Y Y' hY hY' g F hF
      φF ψG hφF hψG a)


/-- The base-change morphism of stack projective bundles: 2-Cartesian over `g`, commuting with
the projections, and carrying the section of each test point to the pulled-back section composed
with the projective-bundle map of the comparison isomorphism `ψG ≪≫ φF⁻¹`. -/
theorem projectiveBundlePullback_sectionsPackage
    {S : Scheme.{u}} {Y Y' : StackOver S}
    (hY : IsDeligneMumford Y.X) (hY' : IsDeligneMumford Y'.X)
    (g : StackOver.Hom Y' Y) (F : StackFiniteLocallyFreeModule Y.X) {r : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (φF : ∀ x : Y.X.toSchPseudofunctor.CoGrothendieck,
      projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F r hF) (projectiveBundlePoint x) ≅
        F.pullback x)
    (ψG : ∀ y : Y'.X.toSchPseudofunctor.CoGrothendieck,
      projectiveBundleTestModule hY' (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g.left F)) (stackFiniteLocallyFree_toEtale_hasRank hY' (stackFiniteLocallyFree_pullback g.left F) r (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t))
        (projectiveBundlePoint y) ≅ (stackFiniteLocallyFree_pullback g.left F).pullback y)
    (hφF : ∀ {x' x : Y.X.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x),
      stackProjNativeComparison Y.X hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F r hF) a ≪≫ φF x' =
        (FiniteLocallyFreeSheaf.pullback a.base).mapIso (φF x) ≪≫
          stackFiniteLocallyFree_trans F a)
    (hψG : ∀ {y' y : Y'.X.toSchPseudofunctor.CoGrothendieck} (a : y' ⟶ y),
      stackProjNativeComparison Y'.X hY' (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g.left F)) (stackFiniteLocallyFree_toEtale_hasRank hY' (stackFiniteLocallyFree_pullback g.left F) r (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t)) a ≪≫ ψG y' =
        (FiniteLocallyFreeSheaf.pullback a.base).mapIso (ψG y) ≪≫
          stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback g.left F) a) :
    ∃ gp : StackOver.Hom (stackProjectiveBundleStack Y' hY' (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g.left F)) (stackFiniteLocallyFree_toEtale_hasRank hY' (stackFiniteLocallyFree_pullback g.left F) r (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t))) (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F r hF)),
      IsTwoCartesian gp.left (stackProjectiveBundleProj Y' hY' (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g.left F)) (stackFiniteLocallyFree_toEtale_hasRank hY' (stackFiniteLocallyFree_pullback g.left F) r (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t))).left (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F r hF)).left g.left ∧
      gp.left ≫ (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F r hF)).left = (stackProjectiveBundleProj Y' hY' (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g.left F)) (stackFiniteLocallyFree_toEtale_hasRank hY' (stackFiniteLocallyFree_pullback g.left F) r (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t))).left ≫ g.left ∧
      ∀ b : (stackProjectiveBundleStack Y' hY' (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g.left F)) (stackFiniteLocallyFree_toEtale_hasRank hY' (stackFiniteLocallyFree_pullback g.left F) r (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t))).X.toSchPseudofunctor.CoGrothendieck,
        HEq (stackProjTestSection Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F r hF) ((Pseudofunctor.CoGrothendieck.map gp.left).obj b)).1
          ((stackProjTestSection Y' hY' (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g.left F)) (stackFiniteLocallyFree_toEtale_hasRank hY' (stackFiniteLocallyFree_pullback g.left F) r (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t)) b).1 ≫
            (projectiveBundleTestPullbackPoint g.left hY' hY (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g.left F)) (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY' (stackFiniteLocallyFree_pullback g.left F) r (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t)) (stackFiniteLocallyFree_toEtale_hasRank hY F r hF) (stackProjTestPoint Y' hY' (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g.left F)) (stackFiniteLocallyFree_toEtale_hasRank hY' (stackFiniteLocallyFree_pullback g.left F) r (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t)) b)
              (ψG (stackProjTestPoint Y' hY' (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g.left F)) (stackFiniteLocallyFree_toEtale_hasRank hY' (stackFiniteLocallyFree_pullback g.left F) r (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t)) b) ≪≫ (φF ((Pseudofunctor.CoGrothendieck.map g.left).obj (stackProjTestPoint Y' hY' (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g.left F)) (stackFiniteLocallyFree_toEtale_hasRank hY' (stackFiniteLocallyFree_pullback g.left F) r (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t)) b))).symm)).val.hom) := by
  let F_et := stackFiniteLocallyFree_toEtale F
  let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY F r hF
  let gF := stackFiniteLocallyFree_pullback g.left F
  let hgr : ∀ (x : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (gF.pullback x).rank t = r :=
    fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t
  let gF_et := stackFiniteLocallyFree_toEtale gF
  let hgF_et := stackFiniteLocallyFree_toEtale_hasRank hY' gF r hgr
  let e : ∀ y : Y'.X.toSchPseudofunctor.CoGrothendieck,
      { e : (projectiveBundleTestFun hY' gF_et hgF_et).obj y ≅
          (projectiveBundleTestFun hY F_et hF_et).obj
            ((Pseudofunctor.CoGrothendieck.map g.left).obj y) //
        e.hom ≫ (projectiveBundleTestπ hY F_et hF_et).app
            ((Pseudofunctor.CoGrothendieck.map g.left).obj y) =
          (projectiveBundleTestπ hY' gF_et hgF_et).app y } :=
    fun y => projectiveBundleTestPullbackPoint g.left hY' hY gF_et F_et hgF_et hF_et y
      (ψG y ≪≫ (φF ((Pseudofunctor.CoGrothendieck.map g.left).obj y)).symm)
  let α := projectiveBundlePullback_sectionsIso hY hY' g F hF φF ψG hφF hψG
  obtain ⟨Lmap, hLproj, hLeq, sq, hA, hfst, hsnd⟩ :=
    totalStackPresheafBaseChangeSquare_eqMap g.left
      Y'.X.isGroupoid Y.X.isGroupoid
      (stackProjectiveBundleSections hY' gF_et hgF_et)
      (stackProjectiveBundleSections hY F_et hF_et) α
  have htri : ∀ {A B X Y : Over (schemeStack S)}, ∀ (p : A ⟶ X) (p' : B ⟶ Y) (u : Y ⟶ X)
      (L : B.left ⟶ A.left), L ≫ p.left = p'.left ≫ u.left → L ≫ A.hom = B.hom := by
    intro A B X Y p p' u L hL
    calc L ≫ A.hom = L ≫ (p.left ≫ X.hom) := congrArg (L ≫ ·) (Over.w p).symm
      _ = (L ≫ p.left) ≫ X.hom := (Category.assoc L p.left X.hom).symm
      _ = (p'.left ≫ u.left) ≫ X.hom := congrArg (· ≫ X.hom) hL
      _ = p'.left ≫ (u.left ≫ X.hom) := Category.assoc p'.left u.left X.hom
      _ = p'.left ≫ Y.hom := congrArg (p'.left ≫ ·) (Over.w u)
      _ = B.hom := Over.w p'
  have hLover : Lmap ≫ (stackProjectiveBundleStack Y hY F_et hF_et).toBase =
      (stackProjectiveBundleStack Y' hY' gF_et hgF_et).toBase :=
    htri (stackProjectiveBundleProj Y hY F_et hF_et)
      (stackProjectiveBundleProj Y' hY' gF_et hgF_et) g Lmap hLproj
  let gp : StackOver.Hom (stackProjectiveBundleStack Y' hY' gF_et hgF_et)
      (stackProjectiveBundleStack Y hY F_et hF_et) := Over.homMk Lmap hLover
  have hCart : IsTwoCartesian gp.left
      (stackProjectiveBundleProj Y' hY' gF_et hgF_et).left
      (stackProjectiveBundleProj Y hY F_et hF_et).left g.left :=
    ⟨sq, hA, hfst, hsnd⟩
  have hgp : gp.left = totalStackPresheafBaseChangeMap g.left
      (stackProjectiveBundleSections hY' gF_et hgF_et)
      (stackProjectiveBundleSections hY F_et hF_et) α.hom := hLeq
  have hproj : gp.left ≫ (stackProjectiveBundleProj Y hY F_et hF_et).left =
      (stackProjectiveBundleProj Y' hY' gF_et hgF_et).left ≫ g.left := hLproj
  have hsec : ∀ b : (stackProjectiveBundleStack Y' hY' gF_et hgF_et).X.toSchPseudofunctor.CoGrothendieck,
      HEq ((Pseudofunctor.CoGrothendieck.map gp.left).obj b).fiber.fiber.down.as
        (α.hom.app (op ⟨b.base, b.fiber.base⟩) b.fiber.fiber.down.as) := fun b => by
    rw [hgp]
    exact totalStackPresheafBaseChangeMap_obj_section g.left
      (stackProjectiveBundleSections hY' gF_et hgF_et)
      (stackProjectiveBundleSections hY F_et hF_et) α.hom b
  refine ⟨gp, hCart, hproj, fun b => ?_⟩
  have hobj : ∀ {Z₁ Z₂ Z₃ : SchPseudofunctor.{u}} (p : Z₁ ⟶ Z₂) (q : Z₂ ⟶ Z₃)
      (c : Z₁.CoGrothendieck), (Pseudofunctor.CoGrothendieck.map (p ≫ q)).obj c =
      (Pseudofunctor.CoGrothendieck.map q).obj ((Pseudofunctor.CoGrothendieck.map p).obj c) := by
    intro Z₁ Z₂ Z₃ p q c
    have h := congrArg (fun F => F.obj c) (Pseudofunctor.CoGrothendieck.map_comp_eq p q)
    simpa using h
  let bP := (Pseudofunctor.CoGrothendieck.map gp.left).obj b
  let yb := stackProjTestPoint Y' hY' gF_et hgF_et b
  let jb := (Pseudofunctor.CoGrothendieck.map g.left).obj yb
  have hpt : stackProjTestPoint Y hY F_et hF_et bP = jb := by
    change (Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY F_et hF_et).left).obj
        ((Pseudofunctor.CoGrothendieck.map gp.left).obj b) =
      (Pseudofunctor.CoGrothendieck.map g.left).obj yb
    calc (Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY F_et hF_et).left).obj
          ((Pseudofunctor.CoGrothendieck.map gp.left).obj b)
        = (Pseudofunctor.CoGrothendieck.map
            (gp.left ≫ (stackProjectiveBundleProj Y hY F_et hF_et).left)).obj b :=
          (hobj gp.left (stackProjectiveBundleProj Y hY F_et hF_et).left b).symm
      _ = (Pseudofunctor.CoGrothendieck.map
            ((stackProjectiveBundleProj Y' hY' gF_et hgF_et).left ≫ g.left)).obj b :=
          congrArg (fun q => (Pseudofunctor.CoGrothendieck.map q).obj b) hproj
      _ = (Pseudofunctor.CoGrothendieck.map g.left).obj
            ((Pseudofunctor.CoGrothendieck.map
              (stackProjectiveBundleProj Y' hY' gF_et hgF_et).left).obj b) :=
          hobj (stackProjectiveBundleProj Y' hY' gF_et hgF_et).left g.left b
      _ = jb := rfl
  have cast_heq : ∀ {α β : Type u} (h : α = β) (a : α), HEq (cast h a) a := by
    intro α β h a
    cases h
    exact HEq.rfl
  have cast_val : ∀ {z₁ z₂ : Y.X.toSchPseudofunctor.CoGrothendieck} (h : z₁ = z₂)
      (a : (stackProjectiveBundleSections hY F_et hF_et).obj (op z₁)),
      (cast (congrArg (fun z => (stackProjectiveBundleSections hY F_et hF_et).obj (op z)) h) a).val =
        cast (congrArg (fun z => z.base ⟶ (projectiveBundleTestFun hY F_et hF_et).obj z) h) a.val := by
    intro z₁ z₂ h a
    cases h
    rfl
  have hsecHEq : HEq (stackProjTestSection Y hY F_et hF_et bP).1
      ((stackProjTestSection Y' hY' gF_et hgF_et b).1 ≫ (e yb).val.hom) := by
    have h1 : HEq ((Pseudofunctor.CoGrothendieck.map gp.left).obj b).fiber.fiber.down.as
        (α.hom.app (op yb) (stackProjTestSection Y' hY' gF_et hgF_et b)) := by
      exact hsec b
    have h2 := cartesianSchemeSections_isoOfPointwise_hom_app_val
      (B := Pseudofunctor.CoGrothendieck.forget Y.X.toSchPseudofunctor)
      (Pseudofunctor.CoGrothendieck.map g.left)
      (projectiveBundleTestπ hY' gF_et hgF_et) (projectiveBundleTestπ hY F_et hF_et)
      (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY' gF_et hgF_et a)
      (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY F_et hF_et a)
      (fun y => (e y).val) (fun y => (e y).property)
      (fun a => projectiveBundleTestNativePullback_restriction Y Y' hY hY' g F hF
        φF ψG hφF hψG a)
      yb (stackProjTestSection Y' hY' gF_et hgF_et b)
    have htype : (stackProjectiveBundleSections hY F_et hF_et).obj
          (op (stackProjTestPoint Y hY F_et hF_et bP)) =
        (stackProjectiveBundleSections hY F_et hF_et).obj (op jb) :=
      congrArg (fun z => (stackProjectiveBundleSections hY F_et hF_et).obj (op z)) hpt
    have hcastEq : cast htype ((Pseudofunctor.CoGrothendieck.map gp.left).obj b).fiber.fiber.down.as =
        α.hom.app (op yb) (stackProjTestSection Y' hY' gF_et hgF_et b) :=
      eq_of_heq ((cast_heq htype _).trans h1)
    have hvalEq : cast (congrArg (fun z => z.base ⟶ (projectiveBundleTestFun hY F_et hF_et).obj z) hpt)
          (((Pseudofunctor.CoGrothendieck.map gp.left).obj b).fiber.fiber.down.as).val =
        (α.hom.app (op yb) (stackProjTestSection Y' hY' gF_et hgF_et b)).val :=
      (cast_val hpt _).symm.trans (congrArg Subtype.val hcastEq)
    exact (cast_heq _ _).symm.trans (heq_of_eq (hvalEq.trans h2))
  exact hsecHEq

end HodgeAtoms.Stack
