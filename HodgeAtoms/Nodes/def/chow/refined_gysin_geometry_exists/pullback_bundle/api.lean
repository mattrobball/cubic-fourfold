module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.pullback_bundle
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_over_field
public import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_proj_flat_over_field
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
public import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
import all HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.pullback_bundle
import all HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack
import all HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.total_stack_presheaf_base_change_map
import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography.api
import all HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The component of an equality of maps of stacks at a point is the transport along that
equality. -/
private theorem totalModificationComponent_eqToIso_symm {P Q : SchPseudofunctor.{u}} {a b : P ⟶ Q}
    (h : a = b) (y : Pseudofunctor.CoGrothendieck P) :
    (totalModificationComponent (eqToIso h).symm y).hom =
      eqToHom (congrArg (fun F => (Pseudofunctor.CoGrothendieck.map F).obj y) h.symm) := by
  subst h
  exact (totalModificationComponent_hom _ _).trans ((Pseudofunctor.CoGrothendieck.ι Q y.base).map_id _)

/-- Restriction along a morphism that is an equality of objects does not change a section, up to
the name of its type. -/
private theorem map_op_heq_of_eq_eqToHom {C : Type (u + 1)} [Category.{u, u + 1} C]
    (F : Cᵒᵖ ⥤ Type u) {a b : C} (h : a = b) (m : a ⟶ b) (hm : m = eqToHom h)
    (s : F.obj (op b)) : HEq (F.map m.op s) s := by
  subst h
  subst hm
  exact heq_of_eq (congrArg (fun m => m s) (F.map_id (op a)))

private theorem comp_eq_eqToHom {C : Type (u + 1)} [Category.{u, u + 1} C] {a b c d : C}
    {e₁ : a = b} {e₂ : b = c} {e₃ : c = d} {m₁ : a ⟶ b} {m₂ : b ⟶ c} {m₃ : c ⟶ d}
    (h₁ : m₁ = eqToHom e₁) (h₂ : m₂ = eqToHom e₂) (h₃ : m₃ = eqToHom e₃) :
    m₁ ≫ m₂ ≫ m₃ = eqToHom (e₁.trans (e₂.trans e₃)) := by
  subst e₁ e₂ e₃ h₁ h₂ h₃
  simp

private theorem eqToIso_app_heq {C : Type (u + 1)} [Category.{u, u + 1} C] {P Q : C ⥤ Type u}
    (h : P = Q) (x : C) (s : P.obj x) : HEq ((eqToIso h).hom.app x s) s := by
  subst h
  exact HEq.rfl

/-- The universal section of the pulled-back bundle is the pullback of the universal section, when
the two sections given by a point are the same. -/
private theorem universal_pullback {K : Type u} [Field K]
    {X' X : StackOver (Spec (CommRingCat.of K))} {r : ℕ}
    (hX' : IsSeparatedDMFiniteType X') (hX : IsSeparatedDMFiniteType X)
    (g : StackOver.Hom X' X) (M : StackFiniteLocallyFreeModule X.X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r M)
    (hVsec : ∀ {Y : StackInGroupoids.{u}}
      (f : Y.toSchPseudofunctor ⟶
        (cartesianBundleSectionStack X.X (bundleSectionSheaf X.X M)).1.toSchPseudofunctor)
      (y : Pseudofunctor.CoGrothendieck Y.toSchPseudofunctor),
      V.universal.1 (op ((Pseudofunctor.CoGrothendieck.map f).obj y)) =
        (M.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
          (eqToHom ((cartesianBundleSectionStack_base_eq (bundleSectionSheaf X.X M) f y).trans
            (congrArg (fun G => G.obj y)
              (Pseudofunctor.CoGrothendieck.map_comp_eq f
                (cartesianBundleSectionStack X.X (bundleSectionSheaf X.X M)).2.1))).symm).op
          (cast (congrArg (fun P => (P ⋙ CategoryTheory.forget AddCommGrpCat).obj
              (op (cartesianBundleSectionStack_base (bundleSectionSheaf X.X M) f y)))
            (bundleSectionSheaf_obj X.X M))
            (cartesianBundleSectionStack_sec (bundleSectionSheaf X.X M) f y)))
    (W : AlgebraicVectorBundleTotalSpaceZeroSection X'.X hX'.1 r
      (stackFiniteLocallyFree_pullback g.left M))
    (hWsec : ∀ {Y : StackInGroupoids.{u}}
      (f : Y.toSchPseudofunctor ⟶
        (cartesianBundleSectionStack X'.X (bundleSectionSheaf X'.X (stackFiniteLocallyFree_pullback g.left M))).1.toSchPseudofunctor)
      (y : Pseudofunctor.CoGrothendieck Y.toSchPseudofunctor),
      W.universal.1 (op ((Pseudofunctor.CoGrothendieck.map f).obj y)) =
        ((stackFiniteLocallyFree_pullback g.left M).carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
          (eqToHom ((cartesianBundleSectionStack_base_eq (bundleSectionSheaf X'.X (stackFiniteLocallyFree_pullback g.left M)) f y).trans
            (congrArg (fun G => G.obj y)
              (Pseudofunctor.CoGrothendieck.map_comp_eq f
                (cartesianBundleSectionStack X'.X (bundleSectionSheaf X'.X (stackFiniteLocallyFree_pullback g.left M))).2.1))).symm).op
          (cast (congrArg (fun P => (P ⋙ CategoryTheory.forget AddCommGrpCat).obj
              (op (cartesianBundleSectionStack_base (bundleSectionSheaf X'.X (stackFiniteLocallyFree_pullback g.left M)) f y)))
            (bundleSectionSheaf_obj X'.X (stackFiniteLocallyFree_pullback g.left M)))
            (cartesianBundleSectionStack_sec (bundleSectionSheaf X'.X (stackFiniteLocallyFree_pullback g.left M)) f y)))
    (gV : StackOver.Hom (bundleTotalSpace hX'.1 W) (bundleTotalSpace hX.1 V))
    (hL : (gV.left.vcomp V.proj : W.total.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) =
      W.proj.vcomp g.left)
    (y : Pseudofunctor.CoGrothendieck (bundleTotalSpace hX'.1 W).X.toSchPseudofunctor)
    (hsec : HEq (cartesianBundleSectionStack_sec (bundleSectionSheaf X.X M) gV.left y)
      (cartesianBundleSectionStack_sec
        (bundleSectionSheaf X'.X (stackFiniteLocallyFree_pullback g.left M))
        (𝟙 W.total.toSchPseudofunctor) y)) :
    (M.carrier.val.map ((Pseudofunctor.CoGrothendieck.mapCompIso W.proj g.left).inv.app y ≫
        (totalModificationComponent (eqToIso (C := W.total.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor)
          (X := gV.left.vcomp V.proj) (Y := W.proj.vcomp g.left) hL).symm y).hom ≫
        (Pseudofunctor.CoGrothendieck.mapCompIso gV.left V.proj).hom.app y).op).hom
      (V.universal.1 (op ((Pseudofunctor.CoGrothendieck.map gV.left).obj y))) =
      W.universal.1 (op y) := by
  have hV : HEq (V.universal.1 (op ((Pseudofunctor.CoGrothendieck.map gV.left).obj y)))
      (cartesianBundleSectionStack_sec (bundleSectionSheaf X.X M) gV.left y) :=
    (heq_of_eq (hVsec gV.left y)).trans
      ((map_op_heq_of_eq_eqToHom _ _ _ rfl _).trans (cast_heq _ _))
  have hW : HEq (W.universal.1 (op y))
      (cartesianBundleSectionStack_sec
        (bundleSectionSheaf X'.X (stackFiniteLocallyFree_pullback g.left M))
        (𝟙 W.total.toSchPseudofunctor) y) :=
    (heq_of_eq (hWsec (𝟙 W.total.toSchPseudofunctor) y)).trans
      ((map_op_heq_of_eq_eqToHom _ _ _ rfl _).trans (cast_heq _ _))
  have hφ := comp_eq_eqToHom
    (e₁ := (congrArg (fun F => F.obj y) (Pseudofunctor.CoGrothendieck.map_comp_eq W.proj g.left)).symm)
    (e₂ := congrArg (fun F => (Pseudofunctor.CoGrothendieck.map F).obj y) hL.symm)
    (e₃ := congrArg (fun F => F.obj y) (Pseudofunctor.CoGrothendieck.map_comp_eq gV.left V.proj))
    (m₁ := (Pseudofunctor.CoGrothendieck.mapCompIso W.proj g.left).inv.app y)
    (m₂ := (totalModificationComponent (eqToIso (C := W.total.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor)
          (X := gV.left.vcomp V.proj) (Y := W.proj.vcomp g.left) hL).symm y).hom)
    (m₃ := (Pseudofunctor.CoGrothendieck.mapCompIso gV.left V.proj).hom.app y)
    rfl (totalModificationComponent_eqToIso_symm hL y) rfl
  exact eq_of_heq ((map_op_heq_of_eq_eqToHom (M.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
    _ _ hφ _).trans (hV.trans (hsec.trans hW.symm)))

/-- Pullback of an algebraic vector bundle along any map of separated finite-type
Deligne-Mumford stacks over a field: the total space of the pulled-back module, with its
projection flat of pure relative dimension `r`, the map to the original total space over
the base map, and compatibility of universal sections when the original bundle has the
canonical universal section. This is the `bundle`, `normalFinite`, `normalFlat`,
`normalDim`, `pullbackBundleMap` and `pullbackBundleUniversal` part of
`RefinedGysinGeometry`. -/
theorem refinedGysinPullbackBundle {K : Type u} [Field K]
    {X' X : StackOver (Spec (CommRingCat.of K))} {r : ℕ}
    (hX' : IsSeparatedDMFiniteType X') (hX : IsSeparatedDMFiniteType X)
    (g : StackOver.Hom X' X) (M : StackFiniteLocallyFreeModule X.X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r M)
    (hVsec : ∀ {Y : StackInGroupoids.{u}}
      (f : Y.toSchPseudofunctor ⟶
        (cartesianBundleSectionStack X.X (bundleSectionSheaf X.X M)).1.toSchPseudofunctor)
      (y : Pseudofunctor.CoGrothendieck Y.toSchPseudofunctor),
      V.universal.1 (op ((Pseudofunctor.CoGrothendieck.map f).obj y)) =
        (M.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
          (eqToHom ((cartesianBundleSectionStack_base_eq (bundleSectionSheaf X.X M) f y).trans
            (congrArg (fun G => G.obj y)
              (Pseudofunctor.CoGrothendieck.map_comp_eq f
                (cartesianBundleSectionStack X.X (bundleSectionSheaf X.X M)).2.1))).symm).op
          (cast (congrArg (fun P => (P ⋙ CategoryTheory.forget AddCommGrpCat).obj
              (op (cartesianBundleSectionStack_base (bundleSectionSheaf X.X M) f y)))
            (bundleSectionSheaf_obj X.X M))
            (cartesianBundleSectionStack_sec (bundleSectionSheaf X.X M) f y))) :
    ∃ (W : AlgebraicVectorBundleTotalSpaceZeroSection X'.X hX'.1 r
        (stackFiniteLocallyFree_pullback g.left M))
      (pullbackMap : StackOver.Hom (bundleTotalSpace hX'.1 W) (bundleTotalSpace hX.1 V)),
      IsSeparatedDMFiniteType (bundleTotalSpace hX'.1 W) ∧
      IsFlatMorphismDMStacks (bundleProj hX'.1 W).left ∧
      IsPureRelativeDimensionDMStacks (bundleProj hX'.1 W).left r ∧
      IsTwoCartesian pullbackMap.left (bundleProj hX'.1 W).left
        (bundleProj hX.1 V).left g.left ∧
      (let N := (bundleTotalSpace hX'.1 W).X.toSchPseudofunctor
       let f : N ⟶ X.X.toSchPseudofunctor :=
         pullbackMap.left.vcomp V.proj
       let f' : N ⟶ X.X.toSchPseudofunctor :=
         W.proj.vcomp g.left
       ∃ α : f ≅ f',
         ∀ y : Pseudofunctor.CoGrothendieck (bundleTotalSpace hX'.1 W).X.toSchPseudofunctor,
           let φ : (Pseudofunctor.CoGrothendieck.map g.left).obj
               ((Pseudofunctor.CoGrothendieck.map W.proj).obj y) ⟶
               (Pseudofunctor.CoGrothendieck.map V.proj).obj
                 ((Pseudofunctor.CoGrothendieck.map pullbackMap.left).obj y) :=
             (Pseudofunctor.CoGrothendieck.mapCompIso W.proj
               g.left).inv.app y ≫
             (totalModificationComponent α.symm y).hom ≫
             (Pseudofunctor.CoGrothendieck.mapCompIso pullbackMap.left
               V.proj).hom.app y
           (M.carrier.val.map φ.op).hom
             (V.universal.1
               (op ((Pseudofunctor.CoGrothendieck.map pullbackMap.left).obj y))) =
             W.universal.1 (op y)) := by
  have vcomp_assoc_aux : ∀ {A B C D : SchPseudofunctor.{u}} (f : A ⟶ B) (g : B ⟶ C)
      (h : C ⟶ D),
      (f.vcomp g).vcomp h = f.vcomp (g.vcomp h) := by
    intro A B C D f g h
    cases f with | mk app nat nn ni nc =>
    cases g with | mk app₁ nat₁ nn₁ ni₁ nc₁ =>
    cases h with | mk app₂ nat₂ nn₂ ni₂ nc₂ =>
    simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
      Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
      Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
    congr 1
    funext a b f
    apply Iso.ext
    ext X
    simp
  obtain ⟨W, hWsec⟩ := exists_algebraicVectorBundleTotalSpaceZeroSection_sec X'.X hX'.1 r
    (stackFiniteLocallyFree_pullback g.left M) (by
      intro x t
      exact (congrArg
        (fun L : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf x.base => L.rank t)
        (stackFiniteLocallyFree_pullback_pullback g.left M x)).trans
          (V.rank_eq ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t))
  let F_V : X.X.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ Type u :=
    (bundleSectionSheaf X.X M).obj ⋙ CategoryTheory.forget AddCommGrpCat
  let F_W : X'.X.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ Type u :=
    (bundleSectionSheaf X'.X (stackFiniteLocallyFree_pullback g.left M)).obj ⋙
      CategoryTheory.forget AddCommGrpCat
  have hα : F_W = (Pseudofunctor.CoGrothendieck.map g.left).op ⋙ F_V := by
    dsimp only [F_W, F_V]
    rw [bundleSectionSheaf_obj, bundleSectionSheaf_obj]
    rfl
  obtain ⟨L, hL, sq, hLeq, hcomm⟩ :=
    totalStackPresheafBaseChangeSquareAt_eqMap_comm_eqToIso g.left X'.X.isGroupoid X.X.isGroupoid
      F_W F_V (eqToIso hα)
  have hbase : L ≫ V.proj.vcomp X.toBase = W.proj.vcomp X'.toBase := by
    change L.vcomp (V.proj.vcomp X.toBase) = W.proj.vcomp X'.toBase
    rw [show L.vcomp (V.proj.vcomp X.toBase) = (L.vcomp V.proj).vcomp X.toBase from
      (vcomp_assoc_aux L V.proj X.toBase).symm]
    change (L ≫ V.proj).vcomp X.toBase = W.proj.vcomp X'.toBase
    change L ≫ V.proj = W.proj ≫ g.left at hL
    rw [hL]
    change (W.proj ≫ g.left).vcomp X.toBase = W.proj.vcomp X'.toBase
    have hg : Pseudofunctor.StrongTrans.vcomp (Over.Hom.left g) X.toBase = X'.toBase := Over.w g
    erw [vcomp_assoc_aux, hg]
    rfl
  let gV : StackOver.Hom (bundleTotalSpace hX'.1 W) (bundleTotalSpace hX.1 V) :=
    Over.homMk L hbase
  obtain ⟨hFlatW, hDimW⟩ :=
    bundleProjection_flatPureRelativeDimension_overBase X' hX' r
      (stackFiniteLocallyFree_pullback g.left M) W
  refine ⟨W, gV,
    bundleTotalSpace_isSeparatedDMFiniteType_overBase X' hX' r
      (stackFiniteLocallyFree_pullback g.left M) W,
    hFlatW, hDimW, ⟨sq.square, sq.apex_eq, sq.fst_heq, sq.snd_heq⟩,
    ⟨eqToIso hL, fun y => ?_⟩⟩
  have hsec : HEq (cartesianBundleSectionStack_sec (bundleSectionSheaf X.X M) L y)
      (cartesianBundleSectionStack_sec
        (bundleSectionSheaf X'.X (stackFiniteLocallyFree_pullback g.left M))
        (𝟙 W.total.toSchPseudofunctor) y) := by
    change HEq (((Pseudofunctor.CoGrothendieck.map L).obj y).fiber.fiber.down.as)
      (y.fiber.fiber.down.as)
    rw [hLeq]
    exact (totalStackPresheafBaseChangeMap_obj_section g.left F_W F_V (eqToIso hα).hom y).trans
      (eqToIso_app_heq hα _ _)
  dsimp only
  exact universal_pullback hX' hX g M V hVsec W hWsec gV hL y hsec

end HodgeAtoms.Stack
