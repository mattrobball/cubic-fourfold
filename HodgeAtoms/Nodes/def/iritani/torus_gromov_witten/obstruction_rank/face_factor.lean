module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift
public import HodgeAtoms.Nodes.Concepts.simplicial_lisse_module_extension
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square

import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothAtlasSplitPair.api
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.alg_space_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public noncomputable section

open CategoryTheory.Limits
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting atlas coordinates is smooth relative to the forgotten
base coordinates. -/
theorem smoothAtlasFaceSmoothFactor
    {B : StackInGroupoids.{u}} {S₀ : Scheme.{u}}
    (h : StackInGroupoids.Hom B (schemeStack S₀))
    (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack (schemeStack S₀))
    (aS : SmoothAtlas (schemeStack S₀).toSchPseudofunctor)
    (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U)
    (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    (hlift : IsSmoothAtlasLift h aS aB k comm)
    (m n : SemiSimplexCategoryᵒᵖ) (φ : m ⟶ n) :
    let U := representedSmoothCech B hB aB
    let V := representedSmoothCech (schemeStack S₀) hS aS
    let l := smoothAtlasCechMap h hB hS aS aB k comm
    ∃ (P : AlgSpace.{u}) (r : U.obj m ⟶ P) (j : P ⟶ U.obj n) (s : P ⟶ V.obj m),
      r ≫ j = U.map φ ∧ r ≫ s = l.app m ∧ smoothSpaceHom r ∧
      @IsTwoCartesian (ofAlgSpace P) (ofAlgSpace (U.obj n)) (ofAlgSpace (V.obj m)) (ofAlgSpace (V.obj n))
        (SpaceMap j) (SpaceMap s) (SpaceMap (l.app n)) (SpaceMap (V.map φ)) := by
  classical
  intro U V l
  let S : StackInGroupoids.{u} := schemeStack S₀
  -- Step 1: Build the algebraic-space pullback `P = U_n ×_{V_n} V_m` and comparison `r : U_m ⟶ P`.
  let Pobj : SchemePresheaf.{u} := pullback (l.app n).hom (V.map φ).hom
  have hP : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace Pobj :=
    isAlgebraicSpace_pullback (l.app n).hom (V.map φ).hom
      (U.obj n).property (V.obj m).property (V.obj n).property
  let P : AlgSpace.{u} := ⟨Pobj, hP⟩
  let j : P ⟶ U.obj n := ObjectProperty.homMk (pullback.fst (l.app n).hom (V.map φ).hom)
  let s : P ⟶ V.obj m := ObjectProperty.homMk (pullback.snd (l.app n).hom (V.map φ).hom)
  have hnat : (U.map φ).hom ≫ (l.app n).hom = (l.app m).hom ≫ (V.map φ).hom :=
    congrArg (·.hom) (l.naturality φ)
  let r : U.obj m ⟶ P := ObjectProperty.homMk (pullback.lift (U.map φ).hom (l.app m).hom hnat)
  have hrj : r ≫ j = U.map φ := by apply ObjectProperty.hom_ext; exact pullback.lift_fst _ _ _
  have hrs : r ≫ s = l.app m := by apply ObjectProperty.hom_ext; exact pullback.lift_snd _ _ _
  have hcart : @IsTwoCartesian (ofAlgSpace P) (ofAlgSpace (U.obj n)) (ofAlgSpace (V.obj m)) (ofAlgSpace (V.obj n))
      (SpaceMap j) (SpaceMap s) (SpaceMap (l.app n)) (SpaceMap (V.map φ)) :=
    algSpacePullbackIsTwoCartesian (A := P) (B := U.obj n) (C := V.obj m) (D := V.obj n)
      (IsPullback.of_hasPullback (l.app n).hom (V.map φ).hom)
  refine ⟨P, r, j, s, hrj, hrs, ?_, hcart⟩
  -- Step 2: Set up the omitted-coordinate index type `I` and equivalence `N ⊕ I ≃ M`.
  let M : Type := Fin (m.unop.len + 1)
  let N : Type := Fin (n.unop.len + 1)
  let ι : N → M := fun a =>
    (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map φ.unop a
  have hι : Function.Injective ι := (SemiSimplexCategory.homEquiv φ.unop).injective
  let I : Type := {i : M // i ∉ Set.range ι}
  have : Finite I := Subtype.finite
  let eNI : N ⊕ I ≃ M := Equiv.ofBijective (Sum.elim ι Subtype.val)
    ⟨by
        rintro (a₁ | c₁) (a₂ | c₂) heq
        · exact congrArg Sum.inl (hι heq)
        · exact (c₂.2 ⟨a₁, heq⟩).elim
        · exact (c₁.2 ⟨a₂, heq.symm⟩).elim
        · exact congrArg Sum.inr (Subtype.ext heq),
      by
        intro i
        by_cases hi : i ∈ Set.range ι
        · exact ⟨Sum.inl hi.choose, hi.choose_spec⟩
        · exact ⟨Sum.inr ⟨i, hi⟩, rfl⟩⟩
  have heNI_inl (a : N) : eNI.symm (ι a) = Sum.inl a := eNI.symm_apply_apply (Sum.inl a)
  have heNI_inr (c : I) : eNI.symm c.1 = Sum.inr c := eNI.symm_apply_apply (Sum.inr c)
  -- Groupoid-valuedness of relative Čech levels.
  have hGrpLevel : ∀ {F G H : SchPseudofunctor.{u}} (hF : IsGroupoidValued F)
      (hH : IsGroupoidValued H) (f : F ⟶ G) (t : H ⟶ G) (J : Type),
      IsGroupoidValued (relativeCechLevel.{u + 1, u, u, u + 1} J f t) := by
    intro F G H hF hH f t J T
    refine twoFibreProduct_isGroupoid.{u, u + 1, u, u + 1}
      (C := Scheme.{u}) (f ≫ relativeCechPowerDiagonal J G) (relativeCechPowerHom J t)
      (fun W => hF W) (fun W => ⟨fun {x y} g => by
        have : ∀ i, IsIso (g i) := fun i => (hH W).all_isIso _
        exact ⟨fun i => inv (g i), funext fun i => IsIso.hom_inv_id (g i),
          funext fun i => IsIso.inv_hom_id (g i)⟩⟩) T
  -- Obtain `L : relativeCechLevel I (𝟙 B) aB.map ⟶ relativeCechLevel I h aS.map` with smooth base change.
  let srcLevel := relativeCechLevel.{u + 1, u, u, u + 1} I (𝟙 B.toSchPseudofunctor) aB.map
  let tgtLevel := relativeCechLevel.{u + 1, u, u, u + 1} I h aS.map
  let fst_src : srcLevel ⟶ B.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      ((𝟙 B.toSchPseudofunctor) ≫ relativeCechPowerDiagonal I B.toSchPseudofunctor)
      (relativeCechPowerHom I aB.map)
  let snd_src : srcLevel ⟶ (schemeStack aB.U).toSchPseudofunctor.comp (catPower I) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      ((𝟙 B.toSchPseudofunctor) ≫ relativeCechPowerDiagonal I B.toSchPseudofunctor)
      (relativeCechPowerHom I aB.map)
  let fst_tgt : tgtLevel ⟶ B.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (h ≫ relativeCechPowerDiagonal I S.toSchPseudofunctor)
      (relativeCechPowerHom I aS.map)
  let snd_tgt : tgtLevel ⟶ (schemeStack aS.U).toSchPseudofunctor.comp (catPower I) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (h ≫ relativeCechPowerDiagonal I S.toSchPseudofunctor)
      (relativeCechPowerHom I aS.map)
  obtain ⟨L, hL_bc, ⟨eFst⟩, ⟨eSnd⟩⟩ :=
    smoothAtlasLevelMap_exists_smooth_baseChange h aS aB k comm hlift I
  -- Model equivalences for the represented Čech levels.
  let idB : B.toSchPseudofunctor ⟶ B.toSchPseudofunctor := 𝟙 B.toSchPseudofunctor
  let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 S.toSchPseudofunctor
  let repB (d : SemiSimplexCategoryᵒᵖ) :=
    (relativeCechAlgebraicSpaceModels hB idB (stackIdentity_isRepresentable B) aB d).1.2
  let repS (d : SemiSimplexCategoryᵒᵖ) :=
    (relativeCechAlgebraicSpaceModels hS idS (stackIdentity_isRepresentable S) aS d).1.2
  let repBm := repB m
  let repBn := repB n
  let repSm := repS m
  let repSn := repS n
  let fst_Bm : relativeCechLevel.{u + 1, u, u, u + 1} M idB aB.map ⟶ B.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (idB ≫ relativeCechPowerDiagonal M B.toSchPseudofunctor)
      (relativeCechPowerHom M aB.map)
  let fst_Bn : relativeCechLevel.{u + 1, u, u, u + 1} N idB aB.map ⟶ B.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (idB ≫ relativeCechPowerDiagonal N B.toSchPseudofunctor)
      (relativeCechPowerHom N aB.map)
  let snd_SI : relativeCechLevel.{u + 1, u, u, u + 1} I idS aS.map ⟶
      (schemeStack aS.U).toSchPseudofunctor.comp (catPower I) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (idS ≫ relativeCechPowerDiagonal I S.toSchPseudofunctor)
      (relativeCechPowerHom I aS.map)
  let reindexB_ι := relativeCechReindex.{u + 1, u, u, u + 1} ι idB aB.map
  let reindexB_I := relativeCechReindex.{u + 1, u, u, u + 1} (Subtype.val : I → M) idB aB.map
  let reindexS_ι := relativeCechReindex.{u + 1, u, u, u + 1} ι idS aS.map
  let reindexS_I := relativeCechReindex.{u + 1, u, u, u + 1} (Subtype.val : I → M) idS aS.map
  -- Thinness of represented Čech levels over `B`.
  have hThinB : ∀ (d : SemiSimplexCategoryᵒᵖ) (T : Scheme.{u}ᵒᵖ),
      Quiver.IsThin ((relativeCechLevel.{u + 1, u, u, u + 1} (Fin (d.unop.len + 1)) idB aB.map).obj ⟨T⟩) := by
    intro d T a b
    refine ⟨fun f₁ f₂ => ?_⟩
    have heq : ((repB d).hom.app ⟨T⟩).toFunctor.map f₁ = ((repB d).hom.app ⟨T⟩).toFunctor.map f₂ :=
      Subsingleton.elim _ _
    let unit := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (repB d).unit ⟨T⟩)
    have h1 := unit.hom.naturality f₁
    have h2 := unit.hom.naturality f₂
    change f₁ ≫ (unit.app b).hom =
      (unit.app a).hom ≫ ((repB d).inv.app ⟨T⟩).toFunctor.map (((repB d).hom.app ⟨T⟩).toFunctor.map f₁) at h1
    change f₂ ≫ (unit.app b).hom =
      (unit.app a).hom ≫ ((repB d).inv.app ⟨T⟩).toFunctor.map (((repB d).hom.app ⟨T⟩).toFunctor.map f₂) at h2
    rw [← cancel_mono (unit.app b).hom, h1, h2, heq]
  -- Pointwise compatibility of `l = smoothAtlasCechMap` with `relativeCechSquarePoint`.
  let h' : B.toSchPseudofunctor ⟶ S.toSchPseudofunctor := h
  let commId : h' ≫ idS ≅ idB ≫ h' :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h').trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h').symm
  obtain ⟨_, hpts⟩ := relativeCechSquareSourceMap_hasPoints hS hB idS idB
    (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable B) h h commId aS aB k comm
  have hl_pt_iso (d : SemiSimplexCategoryᵒᵖ) (T : Scheme.{u}ᵒᵖ) (x : (U.obj d).obj.obj T) :
      Nonempty (((repS d).inv.app ⟨T⟩).toFunctor.obj ⟨⟨(l.app d).hom.app T x⟩⟩ ≅
        relativeCechSquarePoint.{u + 1, u, u, u + 1} commId comm (Fin (d.unop.len + 1)) ⟨T⟩
          (((repB d).inv.app ⟨T⟩).toFunctor.obj ⟨⟨x⟩⟩)) :=
    (relativeCechSquareSourceHasPointsAtForStacks_iff.mp
      (((relativeCechSquareHasPoints_iff.mp hpts) d T).1)) x
  -- Pointwise compatibility of `V.map φ` with `reindexS_ι`.
  have hVmap_iso (T : Scheme.{u}ᵒᵖ) (y : (V.obj m).obj.obj T) :
      Nonempty ((reindexS_ι.app ⟨T⟩).toFunctor.obj ((repSm.inv.app ⟨T⟩).toFunctor.obj ⟨⟨y⟩⟩) ≅
        (repSn.inv.app ⟨T⟩).toFunctor.obj ⟨⟨(V.map φ).hom.app T y⟩⟩) := by
    let z' := (reindexS_ι.app ⟨T⟩).toFunctor.obj ((repSm.inv.app ⟨T⟩).toFunctor.obj ⟨⟨y⟩⟩)
    have heq : ((repSn.hom.app ⟨T⟩).toFunctor.obj z').down.as = (V.map φ).hom.app T y := rfl
    let ptIso : (repSn.hom.app ⟨T⟩).toFunctor.obj z' ≅ ⟨⟨(V.map φ).hom.app T y⟩⟩ :=
      { hom := homOfEq (V.obj n).obj (T := T.unop) heq
        inv := homOfEq (V.obj n).obj (T := T.unop) heq.symm
        hom_inv_id := Discrete.hom_eq
        inv_hom_id := Discrete.hom_eq }
    exact ⟨((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp repSn.unit ⟨T⟩)).app z') ≪≫
      (repSn.inv.app ⟨T⟩).toFunctor.mapIso ptIso⟩
  -- Pointwise compatibility on `P`: for `p ∈ P(T)`, `j(p)` and `s(p)` agree over `S₀` and on `ι`-indexed `aS.U` coordinates.
  have hP_compat (T : Scheme.{u}ᵒᵖ) (p : P.obj.obj T) :
      let zn := (repBn.inv.app ⟨T⟩).toFunctor.obj ⟨⟨j.hom.app T p⟩⟩
      let wm := (repSm.inv.app ⟨T⟩).toFunctor.obj ⟨⟨s.hom.app T p⟩⟩
      pt (yoneda.obj S₀) (T := T.unop) ((h.app ⟨T⟩).toFunctor.obj zn.fst) =
        pt (yoneda.obj S₀) (T := T.unop) wm.fst ∧
      ∀ a : N,
        pt (yoneda.obj aS.U) (T := T.unop) (((SchemeMap k).app ⟨T⟩).toFunctor.obj (zn.snd a)) =
          pt (yoneda.obj aS.U) (T := T.unop) (wm.snd (ι a)) := by
    intro zn wm
    have hcond : (l.app n).hom.app T (j.hom.app T p) = (V.map φ).hom.app T (s.hom.app T p) :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := (l.app n).hom) (g := (V.map φ).hom)) T) p
    obtain ⟨e1⟩ := hl_pt_iso n T (j.hom.app T p)
    obtain ⟨e2⟩ := hVmap_iso T (s.hom.app T p)
    let e3 : (repSn.inv.app ⟨T⟩).toFunctor.obj ⟨⟨(V.map φ).hom.app T (s.hom.app T p)⟩⟩ ≅
        (repSn.inv.app ⟨T⟩).toFunctor.obj ⟨⟨(l.app n).hom.app T (j.hom.app T p)⟩⟩ :=
      (repSn.inv.app ⟨T⟩).toFunctor.mapIso
        { hom := homOfEq (V.obj n).obj (T := T.unop) hcond.symm
          inv := homOfEq (V.obj n).obj (T := T.unop) hcond
          hom_inv_id := Discrete.hom_eq
          inv_hom_id := Discrete.hom_eq }
    let eAll := e2 ≪≫ e3 ≪≫ e1 ≪≫ eqToIso (relativeCechSquarePoint_eq commId comm N ⟨T⟩ zn)
    refine ⟨(hom_eq (yoneda.obj S₀) (T := T.unop) eAll.hom.fst).symm, fun a => ?_⟩
    exact (hom_eq (yoneda.obj aS.U) (T := T.unop) (eAll.hom.snd a)).symm
  -- Step 3: Build `g : ofAlgSpace P ⟶ tgtLevel` and `snd : ofAlgSpace (U.obj m) ⟶ srcLevel`.
  let g_fst : (ofAlgSpace P).toSchPseudofunctor ⟶ B.toSchPseudofunctor :=
    SpaceMap j ≫ repBn.inv ≫ fst_Bn
  let g_snd : (ofAlgSpace P).toSchPseudofunctor ⟶
      (schemeStack aS.U).toSchPseudofunctor.comp (catPower I) :=
    SpaceMap s ≫ repSm.inv ≫ reindexS_I ≫ snd_SI
  have hg_pt (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (p : (ofAlgSpace P).toSchPseudofunctor.obj W) (c : I) :
      pt (yoneda.obj S₀) (T := W.as.unop)
        (((g_fst ≫ h ≫ relativeCechPowerDiagonal I S.toSchPseudofunctor).app W).toFunctor.obj p c) =
      pt (yoneda.obj S₀) (T := W.as.unop)
        (((g_snd ≫ relativeCechPowerHom I aS.map).app W).toFunctor.obj p c) := by
    rcases W with ⟨T⟩
    let wm := (repSm.inv.app ⟨T⟩).toFunctor.obj ⟨⟨s.hom.app T p.down.as⟩⟩
    have h1 := (hP_compat T p.down.as).1
    have h2 : pt (yoneda.obj S₀) (T := T.unop) wm.fst =
        pt (yoneda.obj S₀) (T := T.unop) ((aS.map.app ⟨T⟩).toFunctor.obj (wm.snd c.1)) :=
      hom_eq (yoneda.obj S₀) (T := T.unop) (wm.iso.hom c.1)
    exact h1.trans h2
  let g_cell : g_fst ≫ (h ≫ relativeCechPowerDiagonal I S.toSchPseudofunctor) ≅
      g_snd ≫ relativeCechPowerHom I aS.map :=
    Pseudofunctor.StrongTrans.isoMk
      (fun W => Cat.Hom.isoMk (NatIso.ofComponents (fun p =>
        { hom := fun c => homOfEq (yoneda.obj S₀) (T := W.as.unop) (hg_pt W p c)
          inv := fun c => homOfEq (yoneda.obj S₀) (T := W.as.unop) (hg_pt W p c).symm
          hom_inv_id := funext fun _ => Discrete.hom_eq
          inv_hom_id := funext fun _ => Discrete.hom_eq })
        (fun _ => funext fun _ => Discrete.hom_eq)))
      (fun {_ _} _ => by ext _; funext _; exact Discrete.hom_eq)
  let g : (ofAlgSpace P).toSchPseudofunctor ⟶ tgtLevel :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
      (h ≫ relativeCechPowerDiagonal I S.toSchPseudofunctor)
      (relativeCechPowerHom I aS.map) g_fst g_snd g_cell
  let snd : (ofAlgSpace (U.obj m)).toSchPseudofunctor ⟶ srcLevel :=
    repBm.inv ≫ reindexB_I
  -- Build the comparison 2-cell `sq_comm : SpaceMap r ≫ g ≅ snd ≫ L`.
  -- First, `e_Umap : SpaceMap (U.map φ) ≫ repBn.inv ≅ repBm.inv ≫ reindexB_ι`.
  let e_Umap : SpaceMap (U.map φ) ≫ repBn.inv ≅ repBm.inv ≫ reindexB_ι := by
    refine (Pseudofunctor.StrongTrans.isoMk (fun W => by
      rcases W with ⟨T⟩
      have hthin := hThinB n T
      refine Cat.Hom.isoMk (NatIso.ofComponents (fun x =>
        let z' := (reindexB_ι.app ⟨T⟩).toFunctor.obj ((repBm.inv.app ⟨T⟩).toFunctor.obj x)
        have heq : ((repBn.hom.app ⟨T⟩).toFunctor.obj z').down.as =
            (((SpaceMap (U.map φ)).app ⟨T⟩).toFunctor.obj x).down.as := rfl
        let ptIso : (repBn.hom.app ⟨T⟩).toFunctor.obj z' ≅
            ((SpaceMap (U.map φ)).app ⟨T⟩).toFunctor.obj x :=
          { hom := homOfEq (U.obj n).obj (T := T.unop) heq
            inv := homOfEq (U.obj n).obj (T := T.unop) heq.symm
            hom_inv_id := Discrete.hom_eq
            inv_hom_id := Discrete.hom_eq }
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp repBn.unit ⟨T⟩)).app z') ≪≫
          (repBn.inv.app ⟨T⟩).toFunctor.mapIso ptIso)
        (fun _ => @Subsingleton.elim _ (hthin _ _) _ _)))
      (fun {W W'} f => by
        rcases W with ⟨T⟩
        rcases W' with ⟨T'⟩
        ext x
        have hthin := hThinB n T'
        exact @Subsingleton.elim _ (hthin _ _) _ _)).symm
  let e_rj : (SpaceMap r : (ofAlgSpace (U.obj m)).toSchPseudofunctor ⟶ (ofAlgSpace P).toSchPseudofunctor) ≫
      (SpaceMap j : (ofAlgSpace P).toSchPseudofunctor ⟶ (ofAlgSpace (U.obj n)).toSchPseudofunctor) ≅
      SpaceMap (U.map φ) :=
    eqToIso ((ofPresheafHom_comp_algSpace r.hom j.hom).symm.trans
      (congrArg (ofPresheafHom (C := Scheme.{u})) (congrArg (·.hom) hrj)))
  let e_reindex_fst : reindexB_ι ≫ fst_Bn ≅ reindexB_I ≫ fst_src :=
    Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) (fun {_ _} u => by
      ext z
      simp only [Iso.refl_hom, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Cat.Hom₂.id_app, Pseudofunctor.StrongTrans.comp_naturality_hom_app,
        CategoryTheory.Functor.map_id]
      change 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) = (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
      simp only [Category.id_comp])
  let α_fst : (SpaceMap r ≫ g) ≫ fst_tgt ≅ (snd ≫ L) ≫ fst_tgt :=
    Bicategory.associator (SpaceMap r) g fst_tgt ≪≫
      Bicategory.whiskerLeftIso (SpaceMap r)
        (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} _ _ g_fst g_snd g_cell) ≪≫
      (Bicategory.associator (SpaceMap r) (SpaceMap j) (repBn.inv ≫ fst_Bn)).symm ≪≫
      Bicategory.whiskerRightIso e_rj (repBn.inv ≫ fst_Bn) ≪≫
      (Bicategory.associator (SpaceMap (U.map φ)) repBn.inv fst_Bn).symm ≪≫
      Bicategory.whiskerRightIso e_Umap fst_Bn ≪≫
      Bicategory.associator repBm.inv reindexB_ι fst_Bn ≪≫
      Bicategory.whiskerLeftIso repBm.inv e_reindex_fst ≪≫
      (Bicategory.associator repBm.inv reindexB_I fst_src).symm ≪≫
      Bicategory.whiskerLeftIso snd eFst.symm ≪≫
      (Bicategory.associator snd L fst_tgt).symm
  have hsq_snd_eq (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (ofAlgSpace (U.obj m)).toSchPseudofunctor.obj W) (c : I) :
      pt (yoneda.obj aS.U) (T := W.as.unop)
        ((((SpaceMap r ≫ g).app W).toFunctor.obj x).snd c) =
      pt (yoneda.obj aS.U) (T := W.as.unop)
        ((((snd ≫ L).app W).toFunctor.obj x).snd c) := by
    rcases W with ⟨T⟩
    have hrs_x : s.hom.app T (r.hom.app T x.down.as) = (l.app m).hom.app T x.down.as :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) hrs) T) x.down.as
    let zm := (repBm.inv.app ⟨T⟩).toFunctor.obj x
    obtain ⟨em⟩ := hl_pt_iso m T x.down.as
    let e_hrs : (repSm.inv.app ⟨T⟩).toFunctor.obj ⟨⟨s.hom.app T (r.hom.app T x.down.as)⟩⟩ ≅
        (repSm.inv.app ⟨T⟩).toFunctor.obj ⟨⟨(l.app m).hom.app T x.down.as⟩⟩ :=
      (repSm.inv.app ⟨T⟩).toFunctor.mapIso
        { hom := homOfEq (V.obj m).obj (T := T.unop) hrs_x
          inv := homOfEq (V.obj m).obj (T := T.unop) hrs_x.symm
          hom_inv_id := Discrete.hom_eq
          inv_hom_id := Discrete.hom_eq }
    let eLeft := e_hrs ≪≫ em ≪≫ eqToIso (relativeCechSquarePoint_eq commId comm M ⟨T⟩ zm)
    have hL1 : pt (yoneda.obj aS.U) (T := T.unop)
        ((((SpaceMap r ≫ g).app ⟨T⟩).toFunctor.obj x).snd c) =
        pt (yoneda.obj aS.U) (T := T.unop) (((SchemeMap k).app ⟨T⟩).toFunctor.obj (zm.snd c.1)) :=
      hom_eq (yoneda.obj aS.U) (T := T.unop) (eLeft.hom.snd c.1)
    let eSndApp := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eSnd ⟨T⟩)).app
      ((snd.app ⟨T⟩).toFunctor.obj x)
    have hR1 : pt (yoneda.obj aS.U) (T := T.unop)
        ((((snd ≫ L).app ⟨T⟩).toFunctor.obj x).snd c) =
        pt (yoneda.obj aS.U) (T := T.unop) (((SchemeMap k).app ⟨T⟩).toFunctor.obj (zm.snd c.1)) :=
      hom_eq (yoneda.obj aS.U) (T := T.unop) (eSndApp.hom c)
    exact hL1.trans hR1.symm
  let sq_comm_app (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (ofAlgSpace (U.obj m)).toSchPseudofunctor.obj W) :
      ((SpaceMap r ≫ g).app W).toFunctor.obj x ≅ ((snd ≫ L).app W).toFunctor.obj x :=
    CategoricalPullback.mkIso
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α_fst W)).app x)
      { hom := fun c => homOfEq (yoneda.obj aS.U) (T := W.as.unop) (hsq_snd_eq W x c)
        inv := fun c => homOfEq (yoneda.obj aS.U) (T := W.as.unop) (hsq_snd_eq W x c).symm
        hom_inv_id := funext fun _ => Discrete.hom_eq
        inv_hom_id := funext fun _ => Discrete.hom_eq }
      (funext fun _ => Discrete.hom_eq)
  let sq_comm : SpaceMap r ≫ g ≅ snd ≫ L :=
    Pseudofunctor.StrongTrans.isoMk
      (fun W => Cat.Hom.isoMk (@IsDiscrete.natIso _ _ _ _
        (Pseudofunctor.isDiscrete_ofPresheaf_obj _ _) _ _ (sq_comm_app W)))
      (fun {W W'} u => by
        ext x
        apply CategoricalPullback.hom_ext
        · have hnat_fst := congrArg (fun m => m.toNatTrans.app x) (α_fst.hom.as.naturality u)
          simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hnat_fst
          rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app (SpaceMap r ≫ g) fst_tgt u x,
            Pseudofunctor.StrongTrans.comp_naturality_hom_app (snd ≫ L) fst_tgt u x] at hnat_fst
          change (α_fst.hom.as.app W').toNatTrans.app
              (((ofAlgSpace (U.obj m)).toSchPseudofunctor.map u).toFunctor.obj x) ≫
              ((((snd ≫ L).naturality u).hom.toNatTrans.app x).fst ≫ 𝟙 _) =
            ((((SpaceMap r ≫ g).naturality u).hom.toNatTrans.app x).fst ≫ 𝟙 _) ≫
              (B.toSchPseudofunctor.map u).toFunctor.map ((α_fst.hom.as.app W).toNatTrans.app x) at hnat_fst
          simp only [Category.comp_id] at hnat_fst
          have h3 : (α_fst.hom.as.app W').toNatTrans.app
              (((ofAlgSpace (U.obj m)).toSchPseudofunctor.map u).toFunctor.obj x) =
              ((sq_comm_app W' _).hom).fst := by
            change _ = ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α_fst W')).app _).hom
            simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
          have h4 : (α_fst.hom.as.app W).toNatTrans.app x = ((sq_comm_app W x).hom).fst := by
            change _ = ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α_fst W)).app x).hom
            simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
          change ((sq_comm_app W' _).hom).fst ≫ (((snd ≫ L).naturality u).hom.toNatTrans.app x).fst =
            (((SpaceMap r ≫ g).naturality u).hom.toNatTrans.app x).fst ≫
              (B.toSchPseudofunctor.map u).toFunctor.map ((sq_comm_app W x).hom).fst
          rw [← h3, ← h4]
          exact hnat_fst
        · funext _
          exact Discrete.hom_eq)
  -- Helper: compute `α_fst.hom` on `x` at `⟨T⟩`.
  have hα_fst_eq (T : Scheme.{u}ᵒᵖ) (x : (ofAlgSpace (U.obj m)).toSchPseudofunctor.obj ⟨T⟩) :
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α_fst ⟨T⟩)).app x).hom =
        ((repBn.inv.app ⟨T⟩).toFunctor.map
          (homOfEq (U.obj n).obj (T := T.unop)
            (M := ULift.up (Discrete.mk (j.hom.app T (r.hom.app T x.down.as))))
            (N := ULift.up (Discrete.mk ((U.map φ).hom.app T x.down.as)))
            (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) hrj) T) x.down.as))).fst ≫
        ((e_Umap.hom.as.app ⟨T⟩).toNatTrans.app x).fst ≫
        (eFst.inv.as.app ⟨T⟩).toNatTrans.app ((snd.app ⟨T⟩).toFunctor.obj x) := by
    have h_erj : ((e_rj.hom.as.app ⟨T⟩).toNatTrans.app x) =
        homOfEq (U.obj n).obj (T := T.unop)
          (M := ULift.up (Discrete.mk (j.hom.app T (r.hom.app T x.down.as))))
          (N := ULift.up (Discrete.mk ((U.map φ).hom.app T x.down.as)))
          (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) hrj) T) x.down.as) :=
      Discrete.hom_eq
    simp only [α_fst, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
      Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.associator_hom_as_app,
      Pseudofunctor.StrongTrans.associator_inv_as_app,
      Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app,
      TauCeti.Stack.twoFiberProduct.liftCompFst, e_reindex_fst,
      Pseudofunctor.StrongTrans.isoMk_hom_as_app, Iso.refl_hom,
      Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app, Cat.Hom₂.id_app, eqToHom_refl]
    rw [h_erj]
    change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
        ((repBn.inv.app ⟨T⟩).toFunctor.map _).fst ≫ 𝟙 _ ≫
        ((e_Umap.hom.as.app ⟨T⟩).toNatTrans.app x).fst ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
        (eFst.inv.as.app ⟨T⟩).toNatTrans.app ((snd.app ⟨T⟩).toFunctor.obj x) ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
  -- Step 4: Construct `TwoCartesianSquare g L` with apex `ofAlgSpace (U.obj m)` and `fst = SpaceMap r`.
  let Psq : TwoCartesianSquare g L :=
    { isGroupoidValued_source := (ofAlgSpace P).isGroupoid
      isGroupoidValued_target := hGrpLevel B.isGroupoid (schemeStack aS.U).isGroupoid h aS.map I
      isGroupoidValued_base := hGrpLevel B.isGroupoid (schemeStack aB.U).isGroupoid idB aB.map I
      apex := (ofAlgSpace (U.obj m)).toSchPseudofunctor
      fst := SpaceMap r
      snd := snd
      comm := sq_comm
      isEquivalence := fun T => by
        let Φ := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
          (g.app ⟨T⟩).toFunctor (L.app ⟨T⟩).toFunctor
          ((ofAlgSpace (U.obj m)).toSchPseudofunctor.obj ⟨T⟩)).obj
          { fst := ((SpaceMap r).app ⟨T⟩).toFunctor
            snd := (snd.app ⟨T⟩).toFunctor
            iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sq_comm ⟨T⟩) }
        have hthinPB : ∀ (c d : CategoricalPullback (g.app ⟨T⟩).toFunctor (L.app ⟨T⟩).toFunctor),
            Subsingleton (c ⟶ d) := by
          intro c d
          refine ⟨fun μ₁ μ₂ => CategoricalPullback.hom_ext Discrete.hom_eq ?_⟩
          apply CategoricalPullback.hom_ext
          · have h1 := congrArg (·.fst) μ₁.w
            have h2 := congrArg (·.fst) μ₂.w
            have hfst_eq : μ₁.fst = μ₂.fst := Discrete.hom_eq
            rw [hfst_eq] at h1
            change ((g.app ⟨T⟩).toFunctor.map μ₂.fst).fst ≫ d.iso.hom.fst =
              c.iso.hom.fst ≫ ((L.app ⟨T⟩).toFunctor.map μ₁.snd).fst at h1
            change ((g.app ⟨T⟩).toFunctor.map μ₂.fst).fst ≫ d.iso.hom.fst =
              c.iso.hom.fst ≫ ((L.app ⟨T⟩).toFunctor.map μ₂.snd).fst at h2
            have hLmap : ((L.app ⟨T⟩).toFunctor.map μ₁.snd).fst =
                ((L.app ⟨T⟩).toFunctor.map μ₂.snd).fst := by
              have hci : c.iso.inv.fst ≫ c.iso.hom.fst = 𝟙 _ := congrArg (·.fst) c.iso.inv_hom_id
              calc
                ((L.app ⟨T⟩).toFunctor.map μ₁.snd).fst
                    = (c.iso.inv.fst ≫ c.iso.hom.fst) ≫ ((L.app ⟨T⟩).toFunctor.map μ₁.snd).fst := by
                  rw [hci, Category.id_comp]
                _ = c.iso.inv.fst ≫ (c.iso.hom.fst ≫ ((L.app ⟨T⟩).toFunctor.map μ₁.snd).fst) := by
                  simp only [Category.assoc]
                _ = c.iso.inv.fst ≫ (((g.app ⟨T⟩).toFunctor.map μ₂.fst).fst ≫ d.iso.hom.fst) := by
                  rw [← h1]
                _ = c.iso.inv.fst ≫ (c.iso.hom.fst ≫ ((L.app ⟨T⟩).toFunctor.map μ₂.snd).fst) := by
                  rw [h2]
                _ = ((L.app ⟨T⟩).toFunctor.map μ₂.snd).fst := by
                  rw [← Category.assoc, hci, Category.id_comp]
            let eF := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eFst ⟨T⟩)
            have hn1 := eF.hom.naturality μ₁.snd
            have hn2 := eF.hom.naturality μ₂.snd
            change ((L.app ⟨T⟩).toFunctor.map μ₁.snd).fst ≫ (eF.app d.snd).hom =
              (eF.app c.snd).hom ≫ μ₁.snd.fst at hn1
            change ((L.app ⟨T⟩).toFunctor.map μ₂.snd).fst ≫ (eF.app d.snd).hom =
              (eF.app c.snd).hom ≫ μ₂.snd.fst at hn2
            rw [← cancel_epi (eF.app c.snd).hom, ← hn1, ← hn2, hLmap]
          · funext _
            exact Discrete.hom_eq
        have : Φ.Faithful := ⟨fun _ => Discrete.hom_eq⟩
        have : Φ.Full := by
          refine ⟨fun {x y} μ => ?_⟩
          let zx := (repBm.inv.app ⟨T⟩).toFunctor.obj x
          let zy := (repBm.inv.app ⟨T⟩).toFunctor.obj y
          have hr_eq : r.hom.app T x.down.as = r.hom.app T y.down.as :=
            hom_eq P.obj (T := T.unop) μ.fst
          have hUφ_eq : (U.map φ).hom.app T x.down.as = (U.map φ).hom.app T y.down.as := by
            have hx := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) hrj) T) x.down.as
            have hy := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) hrj) T) y.down.as
            exact hx.symm.trans ((congrArg (j.hom.app T) hr_eq).trans hy)
          let eUxy : ((SpaceMap (U.map φ)).app ⟨T⟩).toFunctor.obj x ≅
              ((SpaceMap (U.map φ)).app ⟨T⟩).toFunctor.obj y :=
            { hom := homOfEq (U.obj n).obj (T := T.unop) hUφ_eq
              inv := homOfEq (U.obj n).obj (T := T.unop) hUφ_eq.symm
              hom_inv_id := Discrete.hom_eq
              inv_hom_id := Discrete.hom_eq }
          let eUmapT := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e_Umap ⟨T⟩)
          let eN : (reindexB_ι.app ⟨T⟩).toFunctor.obj zx ≅ (reindexB_ι.app ⟨T⟩).toFunctor.obj zy :=
            (eUmapT.app x).symm ≪≫ (repBn.inv.app ⟨T⟩).toFunctor.mapIso eUxy ≪≫ eUmapT.app y
          -- Show `eN.hom.fst = μ.snd.fst` from `μ.w`.
          have hΦ_iso_fst (z : (ofAlgSpace (U.obj m)).toSchPseudofunctor.obj ⟨T⟩) :
              (Φ.obj z).iso.hom.fst =
                ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α_fst ⟨T⟩)).app z).hom := by
            change ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sq_comm ⟨T⟩)).app z).hom.fst = _
            simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
              sq_comm, Pseudofunctor.StrongTrans.isoMk_hom_as_app, Cat.Hom.isoMk_hom,
              NatTrans.toCatHom₂_toNatTrans, IsDiscrete.natIso_hom_app, sq_comm_app]
            change ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α_fst ⟨T⟩)).app z).hom = _
            simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
          have hfst_match : eN.hom.fst = μ.snd.fst := by
            have hμw := congrArg (·.fst) μ.w
            change ((g.app ⟨T⟩).toFunctor.map μ.fst).fst ≫ (Φ.obj y).iso.hom.fst =
              (Φ.obj x).iso.hom.fst ≫ ((L.app ⟨T⟩).toFunctor.map μ.snd).fst at hμw
            rw [hΦ_iso_fst x, hΦ_iso_fst y, hα_fst_eq T x, hα_fst_eq T y] at hμw
            let eF := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eFst ⟨T⟩)
            have hLnat : (eF.app ((snd.app ⟨T⟩).toFunctor.obj x)).inv ≫
                ((L.app ⟨T⟩).toFunctor.map μ.snd).fst =
                μ.snd.fst ≫ (eF.app ((snd.app ⟨T⟩).toFunctor.obj y)).inv := by
              have hn := eF.inv.naturality μ.snd
              exact hn.symm
            have hg_comp : ((g.app ⟨T⟩).toFunctor.map μ.fst).fst ≫
                ((repBn.inv.app ⟨T⟩).toFunctor.map
                  (homOfEq (U.obj n).obj (T := T.unop)
                    (M := ULift.up (Discrete.mk (j.hom.app T (r.hom.app T y.down.as))))
                    (N := ULift.up (Discrete.mk ((U.map φ).hom.app T y.down.as)))
                    (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) hrj) T) y.down.as))).fst =
                ((repBn.inv.app ⟨T⟩).toFunctor.map
                  (homOfEq (U.obj n).obj (T := T.unop)
                    (M := ULift.up (Discrete.mk (j.hom.app T (r.hom.app T x.down.as))))
                    (N := ULift.up (Discrete.mk ((U.map φ).hom.app T x.down.as)))
                    (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) hrj) T) x.down.as))).fst ≫
                ((repBn.inv.app ⟨T⟩).toFunctor.map eUxy.hom).fst := by
              have hdisc : ((SpaceMap j).app ⟨T⟩).toFunctor.map μ.fst ≫
                  homOfEq (U.obj n).obj (T := T.unop)
                    (M := ULift.up (Discrete.mk (j.hom.app T (r.hom.app T y.down.as))))
                    (N := ULift.up (Discrete.mk ((U.map φ).hom.app T y.down.as)))
                    (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) hrj) T) y.down.as) =
                  homOfEq (U.obj n).obj (T := T.unop)
                    (M := ULift.up (Discrete.mk (j.hom.app T (r.hom.app T x.down.as))))
                    (N := ULift.up (Discrete.mk ((U.map φ).hom.app T x.down.as)))
                    (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) hrj) T) x.down.as) ≫
                  eUxy.hom := Discrete.hom_eq
              have hmap := congrArg (fun f => ((repBn.inv.app ⟨T⟩).toFunctor.map f).fst) hdisc
              simp only [CategoryTheory.Functor.map_comp] at hmap
              exact hmap
            have hcancel1 :
                ((repBn.inv.app ⟨T⟩).toFunctor.map eUxy.hom).fst ≫
                  ((e_Umap.hom.as.app ⟨T⟩).toNatTrans.app y).fst =
                ((e_Umap.hom.as.app ⟨T⟩).toNatTrans.app x).fst ≫ μ.snd.fst := by
              let m_x := ((repBn.inv.app ⟨T⟩).toFunctor.map
                (homOfEq (U.obj n).obj (T := T.unop)
                  (M := ULift.up (Discrete.mk (j.hom.app T (r.hom.app T x.down.as))))
                  (N := ULift.up (Discrete.mk ((U.map φ).hom.app T x.down.as)))
                  (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) hrj) T) x.down.as))).fst
              have hm_iso : IsIso m_x := (B.isGroupoid T.unop).all_isIso m_x
              have heFy_iso : IsIso ((eF.app ((snd.app ⟨T⟩).toFunctor.obj y)).inv) := inferInstance
              rw [← cancel_epi m_x, ← cancel_mono ((eF.app ((snd.app ⟨T⟩).toFunctor.obj y)).inv)]
              simp only [Category.assoc]
              calc
                m_x ≫ ((repBn.inv.app ⟨T⟩).toFunctor.map eUxy.hom).fst ≫
                    ((e_Umap.hom.as.app ⟨T⟩).toNatTrans.app y).fst ≫
                    (eF.app ((snd.app ⟨T⟩).toFunctor.obj y)).inv
                    = (m_x ≫ ((repBn.inv.app ⟨T⟩).toFunctor.map eUxy.hom).fst) ≫
                        ((e_Umap.hom.as.app ⟨T⟩).toNatTrans.app y).fst ≫
                        (eF.app ((snd.app ⟨T⟩).toFunctor.obj y)).inv := by
                  simp only [Category.assoc]
                _ = ((g.app ⟨T⟩).toFunctor.map μ.fst).fst ≫
                      ((repBn.inv.app ⟨T⟩).toFunctor.map
                        (homOfEq (U.obj n).obj (T := T.unop)
                          (M := ULift.up (Discrete.mk (j.hom.app T (r.hom.app T y.down.as))))
                          (N := ULift.up (Discrete.mk ((U.map φ).hom.app T y.down.as)))
                          (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) hrj) T) y.down.as))).fst ≫
                      ((e_Umap.hom.as.app ⟨T⟩).toNatTrans.app y).fst ≫
                      (eF.app ((snd.app ⟨T⟩).toFunctor.obj y)).inv := by
                  rw [← hg_comp]; simp only [Category.assoc]
                _ = m_x ≫ ((e_Umap.hom.as.app ⟨T⟩).toNatTrans.app x).fst ≫
                      (eF.app ((snd.app ⟨T⟩).toFunctor.obj x)).inv ≫
                      ((L.app ⟨T⟩).toFunctor.map μ.snd).fst := by
                  simpa only [Category.assoc, eF, Iso.app_inv, Cat.Hom.toNatIso_inv,
                    Pseudofunctor.StrongTrans.isoApp_inv] using hμw
                _ = m_x ≫ ((e_Umap.hom.as.app ⟨T⟩).toNatTrans.app x).fst ≫ μ.snd.fst ≫
                      (eF.app ((snd.app ⟨T⟩).toFunctor.obj y)).inv := by
                  rw [hLnat]
            have hih : (eUmapT.app x).inv.fst ≫ ((e_Umap.hom.as.app ⟨T⟩).toNatTrans.app x).fst = 𝟙 _ := by
              have h := congrArg (·.fst) (eUmapT.app x).inv_hom_id
              have h_eq : (eUmapT.app x).hom.fst = ((e_Umap.hom.as.app ⟨T⟩).toNatTrans.app x).fst := by
                simp only [eUmapT, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
              change (eUmapT.app x).inv.fst ≫ (eUmapT.app x).hom.fst = 𝟙 _ at h
              rwa [h_eq] at h
            change (eUmapT.app x).inv.fst ≫ (((repBn.inv.app ⟨T⟩).toFunctor.map eUxy.hom).fst ≫
                (eUmapT.app y).hom.fst) = μ.snd.fst
            have h_eq_app : (eUmapT.app y).hom.fst = ((e_Umap.hom.as.app ⟨T⟩).toNatTrans.app y).fst := by
              simp only [eUmapT, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
            rw [h_eq_app, hcancel1, ← Category.assoc, hih, Category.id_comp]
          -- Reassemble a morphism `zx ⟶ zy` in `relativeCechLevel M idB aB.map`.
          have hsnd_eq : ∀ i : M, pt (yoneda.obj aB.U) (T := T.unop) (zx.snd i) =
              pt (yoneda.obj aB.U) (T := T.unop) (zy.snd i) := by
            intro i
            have hi : eNI (eNI.symm i) = i := eNI.apply_symm_apply i
            rw [← hi]
            cases hcase : eNI.symm i with
            | inl a => exact hom_eq (yoneda.obj aB.U) (T := T.unop) (eN.hom.snd a)
            | inr c => exact hom_eq (yoneda.obj aB.U) (T := T.unop) (μ.snd.snd c)
          let mZ : zx ⟶ zy :=
            { fst := μ.snd.fst
              snd := fun i => homOfEq (yoneda.obj aB.U) (T := T.unop) (hsnd_eq i)
              w := funext fun i => by
                have hi : eNI (eNI.symm i) = i := eNI.apply_symm_apply i
                have hw_gen : ∀ (i' : M) (s' : N ⊕ I) (hs : eNI.symm i' = s'),
                    μ.snd.fst ≫ zy.iso.hom i' =
                      zx.iso.hom i' ≫ (aB.map.app ⟨T⟩).toFunctor.map
                        (homOfEq (yoneda.obj aB.U) (T := T.unop) (hsnd_eq i')) := by
                  intro i' s' hs
                  have hi' : i' = eNI s' := by simpa [hs] using (eNI.apply_symm_apply i').symm
                  subst hi'
                  cases s' with
                  | inl a =>
                    have h1 := congrFun eN.hom.w a
                    have h2 : homOfEq (yoneda.obj aB.U) (T := T.unop) (hsnd_eq (ι a)) = eN.hom.snd a :=
                      Discrete.hom_eq
                    rw [← hfst_match, h2]
                    exact h1
                  | inr c =>
                    have h1 := congrFun μ.snd.w c
                    have h2 : homOfEq (yoneda.obj aB.U) (T := T.unop) (hsnd_eq c.1) = μ.snd.snd c :=
                      Discrete.hom_eq
                    rw [h2]
                    exact h1
                exact hw_gen i (eNI.symm i) rfl }
          -- Apply `repBm.hom` to get `x = y`.
          let counit := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp repBm.counit ⟨T⟩)
          let hxy_hom : x ⟶ y := (counit.app x).inv ≫ (repBm.hom.app ⟨T⟩).toFunctor.map mZ ≫ (counit.app y).hom
          refine ⟨hxy_hom, (hthinPB _ _).elim _ _⟩
        have : Φ.EssSurj := by
          refine ⟨fun c => ?_⟩
          let p : P.obj.obj T := c.fst.down.as
          let xn : (U.obj n).obj.obj T := j.hom.app T p
          let ym : (V.obj m).obj.obj T := s.hom.app T p
          let zn := (repBn.inv.app ⟨T⟩).toFunctor.obj ⟨⟨xn⟩⟩
          let wm := (repSm.inv.app ⟨T⟩).toFunctor.obj ⟨⟨ym⟩⟩
          let q : srcLevel.obj ⟨T⟩ := c.snd
          let eF := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eFst ⟨T⟩)
          let eS := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eSnd ⟨T⟩)
          let β : zn.fst ≅ q.fst :=
            { hom := c.iso.hom.fst ≫ (eF.app q).hom
              inv := (eF.app q).inv ≫ c.iso.inv.fst
              hom_inv_id := by
                rw [Category.assoc, ← Category.assoc (eF.app q).hom, Iso.hom_inv_id, Category.id_comp]
                exact congrArg (·.fst) c.iso.hom_inv_id
              inv_hom_id := by
                have hcih : c.iso.inv.fst ≫ c.iso.hom.fst = 𝟙 _ := congrArg (·.fst) c.iso.inv_hom_id
                rw [Category.assoc, ← Category.assoc c.iso.inv.fst, hcih, Category.id_comp, Iso.inv_hom_id] }
          -- Reassemble `zm : relativeCechLevel M idB aB.map` at `⟨T⟩`.
          let mkSnd (s' : N ⊕ I) : (schemeStack aB.U).toSchPseudofunctor.obj ⟨T⟩ :=
            match s' with
            | Sum.inl a => zn.snd a
            | Sum.inr ci => q.snd ci
          let mkHom (s' : N ⊕ I) : zn.fst ⟶ (aB.map.app ⟨T⟩).toFunctor.obj (mkSnd s') :=
            match s' with
            | Sum.inl a => zn.iso.hom a
            | Sum.inr ci => β.hom ≫ q.iso.hom ci
          let mkInv (s' : N ⊕ I) : (aB.map.app ⟨T⟩).toFunctor.obj (mkSnd s') ⟶ zn.fst :=
            match s' with
            | Sum.inl a => zn.iso.inv a
            | Sum.inr ci => q.iso.inv ci ≫ β.inv
          let zm : (relativeCechLevel.{u + 1, u, u, u + 1} M idB aB.map).obj ⟨T⟩ :=
            { fst := zn.fst
              snd := fun i => mkSnd (eNI.symm i)
              iso :=
                { hom := fun i => mkHom (eNI.symm i)
                  inv := fun i => mkInv (eNI.symm i)
                  hom_inv_id := funext fun i => by
                    change mkHom (eNI.symm i) ≫ mkInv (eNI.symm i) = 𝟙 _
                    generalize eNI.symm i = s'
                    cases s' with
                    | inl a => exact congrFun zn.iso.hom_inv_id a
                    | inr ci =>
                      have hqhi : q.iso.hom ci ≫ q.iso.inv ci = 𝟙 _ := congrFun q.iso.hom_inv_id ci
                      simp only [mkHom, mkInv, Category.assoc, ← Category.assoc (q.iso.hom ci),
                        hqhi, Category.id_comp, β.hom_inv_id]
                  inv_hom_id := funext fun i => by
                    change mkInv (eNI.symm i) ≫ mkHom (eNI.symm i) = 𝟙 _
                    generalize eNI.symm i = s'
                    cases s' with
                    | inl a => exact congrFun zn.iso.inv_hom_id a
                    | inr ci =>
                      have hqih : q.iso.inv ci ≫ q.iso.hom ci = 𝟙 _ := congrFun q.iso.inv_hom_id ci
                      simp only [mkHom, mkInv, Category.assoc, ← Category.assoc β.inv,
                        β.inv_hom_id, Category.id_comp, hqih]
                      rfl } }
          let x : (ofAlgSpace (U.obj m)).toSchPseudofunctor.obj ⟨T⟩ :=
            (repBm.hom.app ⟨T⟩).toFunctor.obj zm
          let unitBm := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp repBm.unit ⟨T⟩)
          -- Iso `iso_zm_zn : reindexB_ι zm ≅ zn` with `fst = 𝟙 zn.fst`.
          have h_inl_w (a : N) (s' : N ⊕ I) (hs : s' = Sum.inl a) (he : mkSnd s' = zn.snd a) :
              𝟙 zn.fst ≫ zn.iso.hom a = mkHom s' ≫ (aB.map.app ⟨T⟩).toFunctor.map (eqToHom he) := by
            subst hs
            simp only [mkHom, eqToHom_refl, Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
          let iso_zm_zn : (reindexB_ι.app ⟨T⟩).toFunctor.obj zm ≅ zn :=
            CategoricalPullback.mkIso (Iso.refl zn.fst)
              { hom := fun a => eqToHom (by change mkSnd (eNI.symm (ι a)) = zn.snd a; rw [heNI_inl a])
                inv := fun a => eqToHom (by change zn.snd a = mkSnd (eNI.symm (ι a)); rw [heNI_inl a])
                hom_inv_id := funext fun _ => Discrete.hom_eq
                inv_hom_id := funext fun _ => Discrete.hom_eq }
              (funext fun a => h_inl_w a (eNI.symm (ι a)) (heNI_inl a)
                (by rw [heNI_inl a]))
          -- Iso `iso_zm_q : reindexB_I zm ≅ q` with `fst = β.hom`.
          have h_inr_w (ci : I) (s' : N ⊕ I) (hs : s' = Sum.inr ci) (he : mkSnd s' = q.snd ci) :
              β.hom ≫ q.iso.hom ci = mkHom s' ≫ (aB.map.app ⟨T⟩).toFunctor.map (eqToHom he) := by
            subst hs
            simp only [mkHom, eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id]
          let iso_zm_q : (reindexB_I.app ⟨T⟩).toFunctor.obj zm ≅ q :=
            CategoricalPullback.mkIso β
              { hom := fun ci => eqToHom (by change mkSnd (eNI.symm ci.1) = q.snd ci; rw [heNI_inr ci])
                inv := fun ci => eqToHom (by change q.snd ci = mkSnd (eNI.symm ci.1); rw [heNI_inr ci])
                hom_inv_id := funext fun _ => Discrete.hom_eq
                inv_hom_id := funext fun _ => Discrete.hom_eq }
              (funext fun ci => h_inr_w ci (eNI.symm ci.1) (heNI_inr ci)
                (by rw [heNI_inr ci]))
          -- Step 4c.1: Prove `r(x) = p` in `P(T)`.
          have hr_x_eq : r.hom.app T x.down.as = p := by
            apply (yonedaEquiv (X := T.unop) (F := P.obj)).symm.injective
            apply pullback.hom_ext
            · change yonedaEquiv.symm (r.hom.app T x.down.as) ≫ j.hom = yonedaEquiv.symm p ≫ j.hom
              rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right]
              apply congrArg yonedaEquiv.symm
              have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) hrj) T) x.down.as
              change (r ≫ j).hom.app T x.down.as = xn
              rw [h1]
              -- Show `(U.map φ).hom.app T x.down.as = xn`.
              let iso_Uφ : (reindexB_ι.app ⟨T⟩).toFunctor.obj ((repBm.inv.app ⟨T⟩).toFunctor.obj x) ≅ zn :=
                (reindexB_ι.app ⟨T⟩).toFunctor.mapIso (unitBm.app zm).symm ≪≫ iso_zm_zn
              let counitBn := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp repBn.counit ⟨T⟩)
              let iso_Un := (repBn.hom.app ⟨T⟩).toFunctor.mapIso iso_Uφ ≪≫ counitBn.app ⟨⟨xn⟩⟩
              exact hom_eq (U.obj n).obj (T := T.unop) iso_Un.hom
            · change yonedaEquiv.symm (r.hom.app T x.down.as) ≫ s.hom = yonedaEquiv.symm p ≫ s.hom
              rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right]
              apply congrArg yonedaEquiv.symm
              have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) hrs) T) x.down.as
              change (r ≫ s).hom.app T x.down.as = ym
              rw [h1]
              -- Show `(l.app m).hom.app T x.down.as = ym`.
              obtain ⟨em⟩ := hl_pt_iso m T x.down.as
              let e_lm_pt := em ≪≫ eqToIso (relativeCechSquarePoint_eq commId comm M ⟨T⟩
                ((repBm.inv.app ⟨T⟩).toFunctor.obj x))
              have h_fst_S0 : pt (yoneda.obj S₀) (T := T.unop)
                  ((h.app ⟨T⟩).toFunctor.obj ((repBm.inv.app ⟨T⟩).toFunctor.obj x).fst) =
                  pt (yoneda.obj S₀) (T := T.unop) wm.fst := by
                have h_unit : pt (yoneda.obj S₀) (T := T.unop)
                    ((h.app ⟨T⟩).toFunctor.obj ((repBm.inv.app ⟨T⟩).toFunctor.obj x).fst) =
                    pt (yoneda.obj S₀) (T := T.unop) ((h.app ⟨T⟩).toFunctor.obj zm.fst) :=
                  hom_eq (yoneda.obj S₀) (T := T.unop) ((h.app ⟨T⟩).toFunctor.map (unitBm.app zm).inv.fst)
                exact h_unit.trans (hP_compat T p).1
              have h_snd_aSU (i : M) : pt (yoneda.obj aS.U) (T := T.unop)
                  (((SchemeMap k).app ⟨T⟩).toFunctor.obj (((repBm.inv.app ⟨T⟩).toFunctor.obj x).snd i)) =
                  pt (yoneda.obj aS.U) (T := T.unop) (wm.snd i) := by
                have h_unit : pt (yoneda.obj aS.U) (T := T.unop)
                    (((SchemeMap k).app ⟨T⟩).toFunctor.obj (((repBm.inv.app ⟨T⟩).toFunctor.obj x).snd i)) =
                    pt (yoneda.obj aS.U) (T := T.unop)
                      (((SchemeMap k).app ⟨T⟩).toFunctor.obj (zm.snd i)) :=
                  hom_eq (yoneda.obj aS.U) (T := T.unop)
                    (((SchemeMap k).app ⟨T⟩).toFunctor.map ((unitBm.app zm).inv.snd i))
                rw [h_unit]
                have hi : eNI (eNI.symm i) = i := eNI.apply_symm_apply i
                rw [← hi]
                change pt (yoneda.obj aS.U) (T := T.unop)
                    (((SchemeMap k).app ⟨T⟩).toFunctor.obj (mkSnd (eNI.symm (eNI (eNI.symm i))))) =
                  pt (yoneda.obj aS.U) (T := T.unop) (wm.snd (eNI (eNI.symm i)))
                rw [eNI.symm_apply_apply]
                cases hcase : eNI.symm i with
                | inl a => exact (hP_compat T p).2 a
                | inr ci =>
                  have h1 : pt (yoneda.obj aS.U) (T := T.unop) (wm.snd ci.1) =
                      pt (yoneda.obj aS.U) (T := T.unop) (((L.app ⟨T⟩).toFunctor.obj q).snd ci) :=
                    hom_eq (yoneda.obj aS.U) (T := T.unop) (c.iso.hom.snd ci)
                  have h2 : pt (yoneda.obj aS.U) (T := T.unop) (((L.app ⟨T⟩).toFunctor.obj q).snd ci) =
                      pt (yoneda.obj aS.U) (T := T.unop) (((SchemeMap k).app ⟨T⟩).toFunctor.obj (q.snd ci)) :=
                    hom_eq (yoneda.obj aS.U) (T := T.unop) ((eS.app q).hom ci)
                  exact (h1.trans h2).symm
              let iso_S_pt : relativeCechSquarePoint.{u + 1, u, u, u + 1} commId comm M ⟨T⟩
                  ((repBm.inv.app ⟨T⟩).toFunctor.obj x) ≅ wm :=
                eqToIso (relativeCechSquarePoint_eq commId comm M ⟨T⟩
                  ((repBm.inv.app ⟨T⟩).toFunctor.obj x)) ≪≫
                CategoricalPullback.mkIso
                  { hom := homOfEq (yoneda.obj S₀) (T := T.unop) h_fst_S0
                    inv := homOfEq (yoneda.obj S₀) (T := T.unop) h_fst_S0.symm
                    hom_inv_id := Discrete.hom_eq
                    inv_hom_id := Discrete.hom_eq }
                  { hom := fun i => homOfEq (yoneda.obj aS.U) (T := T.unop) (h_snd_aSU i)
                    inv := fun i => homOfEq (yoneda.obj aS.U) (T := T.unop) (h_snd_aSU i).symm
                    hom_inv_id := funext fun _ => Discrete.hom_eq
                    inv_hom_id := funext fun _ => Discrete.hom_eq }
                  (funext fun _ => Discrete.hom_eq)
              let counitSm := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp repSm.counit ⟨T⟩)
              let iso_Vm := (counitSm.app ⟨⟨(l.app m).hom.app T x.down.as⟩⟩).symm ≪≫
                (repSm.hom.app ⟨T⟩).toFunctor.mapIso (em ≪≫ iso_S_pt) ≪≫ counitSm.app ⟨⟨ym⟩⟩
              exact hom_eq (V.obj m).obj (T := T.unop) iso_Vm.hom
          -- Step 4c.2: Build the iso `Φ.obj x ≅ c`.
          let fstIso : ((SpaceMap r).app ⟨T⟩).toFunctor.obj x ≅ c.fst :=
            { hom := homOfEq P.obj (T := T.unop) hr_x_eq
              inv := homOfEq P.obj (T := T.unop) hr_x_eq.symm
              hom_inv_id := Discrete.hom_eq
              inv_hom_id := Discrete.hom_eq }
          let sndIso : (snd.app ⟨T⟩).toFunctor.obj x ≅ c.snd :=
            (reindexB_I.app ⟨T⟩).toFunctor.mapIso (unitBm.app zm).symm ≪≫ iso_zm_q
          refine ⟨x, ⟨CategoricalPullback.mkIso fstIso sndIso ?_⟩⟩
          apply CategoricalPullback.hom_ext
          · -- `.fst` component in `B.obj ⟨T⟩`: use thinness of `relativeCechLevel N idB aB.map`!
            have hΦ_iso_fst_x : (Φ.obj x).iso.hom.fst =
                ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α_fst ⟨T⟩)).app x).hom := by
              change ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sq_comm ⟨T⟩)).app x).hom.fst = _
              simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
                sq_comm, Pseudofunctor.StrongTrans.isoMk_hom_as_app, Cat.Hom.isoMk_hom,
                NatTrans.toCatHom₂_toNatTrans, IsDiscrete.natIso_hom_app, sq_comm_app]
              change ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α_fst ⟨T⟩)).app x).hom = _
              simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
            change ((g.app ⟨T⟩).toFunctor.map fstIso.hom).fst ≫ c.iso.hom.fst =
              (Φ.obj x).iso.hom.fst ≫ ((L.app ⟨T⟩).toFunctor.map sndIso.hom).fst
            rw [hΦ_iso_fst_x, hα_fst_eq T x]
            have hLnat : (eF.app ((snd.app ⟨T⟩).toFunctor.obj x)).inv ≫
                ((L.app ⟨T⟩).toFunctor.map sndIso.hom).fst =
                sndIso.hom.fst ≫ (eF.app q).inv := (eF.inv.naturality sndIso.hom).symm
            have h1_rhs :
                (((repBn.inv.app ⟨T⟩).toFunctor.map
                  (homOfEq (U.obj n).obj (T := T.unop)
                    (M := ULift.up (Discrete.mk (j.hom.app T (r.hom.app T x.down.as))))
                    (N := ULift.up (Discrete.mk ((U.map φ).hom.app T x.down.as)))
                    (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) hrj) T) x.down.as))).fst ≫
                  ((e_Umap.hom.as.app ⟨T⟩).toNatTrans.app x).fst ≫
                  (eFst.inv.as.app ⟨T⟩).toNatTrans.app ((snd.app ⟨T⟩).toFunctor.obj x)) ≫
                  ((L.app ⟨T⟩).toFunctor.map sndIso.hom).fst =
                ((repBn.inv.app ⟨T⟩).toFunctor.map
                  (homOfEq (U.obj n).obj (T := T.unop)
                    (M := ULift.up (Discrete.mk (j.hom.app T (r.hom.app T x.down.as))))
                    (N := ULift.up (Discrete.mk ((U.map φ).hom.app T x.down.as)))
                    (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) hrj) T) x.down.as))).fst ≫
                  ((e_Umap.hom.as.app ⟨T⟩).toNatTrans.app x).fst ≫
                  (unitBm.app zm).inv.fst ≫ c.iso.hom.fst := by
              have heFinv : (eFst.inv.as.app ⟨T⟩).toNatTrans.app ((snd.app ⟨T⟩).toFunctor.obj x) =
                  (eF.app ((snd.app ⟨T⟩).toFunctor.obj x)).inv := by
                simp only [eF, Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
              rw [heFinv]
              simp only [Category.assoc]
              rw [hLnat]
              have hsnd_fst : sndIso.hom.fst = (unitBm.app zm).inv.fst ≫ (c.iso.hom.fst ≫ (eF.app q).hom) := rfl
              rw [hsnd_fst]
              simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
            rw [h1_rhs]
            -- Compare the two morphisms `(repBn.inv (j(r(x)))) ⟶ zn` in the thin category `relativeCechLevel N idB aB.map`!
            let m₁ : (repBn.inv.app ⟨T⟩).toFunctor.obj ⟨⟨j.hom.app T (r.hom.app T x.down.as)⟩⟩ ⟶ zn :=
              (repBn.inv.app ⟨T⟩).toFunctor.map (((SpaceMap j).app ⟨T⟩).toFunctor.map fstIso.hom)
            let m₂ : (repBn.inv.app ⟨T⟩).toFunctor.obj ⟨⟨j.hom.app T (r.hom.app T x.down.as)⟩⟩ ⟶ zn :=
              (repBn.inv.app ⟨T⟩).toFunctor.map
                (homOfEq (U.obj n).obj (T := T.unop)
                  (M := ULift.up (Discrete.mk (j.hom.app T (r.hom.app T x.down.as))))
                  (N := ULift.up (Discrete.mk ((U.map φ).hom.app T x.down.as)))
                  (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) hrj) T) x.down.as)) ≫
              ((e_Umap.hom.as.app ⟨T⟩).toNatTrans.app x) ≫
              (reindexB_ι.app ⟨T⟩).toFunctor.map (unitBm.app zm).inv ≫
              iso_zm_zn.hom
            have hm12 : m₁ = m₂ := @Subsingleton.elim _ (hThinB n T _ _) _ _
            have hm12_fst := congrArg (·.fst) hm12
            have hm2_fst : m₂.fst =
                ((repBn.inv.app ⟨T⟩).toFunctor.map
                  (homOfEq (U.obj n).obj (T := T.unop)
                    (M := ULift.up (Discrete.mk (j.hom.app T (r.hom.app T x.down.as))))
                    (N := ULift.up (Discrete.mk ((U.map φ).hom.app T x.down.as)))
                    (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) hrj) T) x.down.as))).fst ≫
                  ((e_Umap.hom.as.app ⟨T⟩).toNatTrans.app x).fst ≫
                  (unitBm.app zm).inv.fst := by
              change _ ≫ _ ≫ _ ≫ 𝟙 zn.fst = _
              rw [Category.comp_id]
              rfl
            have hm1_fst : m₁.fst = ((g.app ⟨T⟩).toFunctor.map fstIso.hom).fst := rfl
            rw [← hm1_fst, hm12_fst, hm2_fst]
            simp only [Category.assoc]
          · funext _
            exact Discrete.hom_eq
        exact { } }
  exact hL_bc Psq

end HodgeAtoms.Stack
