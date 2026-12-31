module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.rank_bound
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory DirectSum Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

private def schemeStack_coGrothendieck_hom {W U : Scheme.{u}} (h : W ⟶ U) :
    (⟨W, show ULift.{u + 1} (Discrete (W ⟶ U)) from ⟨⟨h⟩⟩⟩ :
      Pseudofunctor.CoGrothendieck (schemeStack U).toSchPseudofunctor) ⟶
    ⟨U, show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩⟩ :=
  ⟨h, eqToHom (by
    change (⟨⟨h⟩⟩ : ULift.{u + 1} (Discrete (W ⟶ U))) = ⟨⟨h ≫ 𝟙 U⟩⟩
    simp)⟩

/-- Only finitely many rank loci are nonempty. -/
@[blueprint "equivariant_rank_locus_finite"]
theorem equivariantRankLocus_finite (F : AffineEquivariantDMStack k r)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X) :
    {s : ℕ | Nonempty (GeometricPoint
      (equivariantRankLocus F N s).locus.toStackOver.X)}.Finite := by
  obtain ⟨A, hQC, _⟩ := (show StackOver.IsFiniteType F.toStackOver from F.isDM.2.2).exists_atlas
  haveI : QuasiCompact (F.toStackOver.atlasStr A) := hQC
  haveI : CompactSpace A.U := QuasiCompact.compactSpace_of_compactSpace (F.toStackOver.atlasStr A)
  let M : StackFiniteLocallyFreeModule F.toStackOver.X :=
    stackFiniteLocallyFree_pullback
      (stackActionQuotientAtlasMap Tgrp F.stack F.action).left N
  let u_obj : Pseudofunctor.CoGrothendieck F.toStackOver.X.toSchPseudofunctor :=
    ⟨A.U, (A.map.app ⟨op A.U⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)⟩
  let E_U : FiniteLocallyFreeSheaf A.U := M.pullback u_obj
  have hfin : (Set.range (E_U.rank : A.U → ℕ)).Finite :=
    (isCompact_range E_U.rank.continuous).finite_of_discrete
  refine hfin.subset ?_
  rintro s ⟨p⟩
  let L := equivariantRankLocus F N s
  let inclMap := coherentActionUnderlyingMap Tgrp L.locus.stack L.locus.action F.stack F.action
    L.inclusion
  let KSpec : Scheme.{u} := Spec (CommRingCat.of p.K)
  let y_map : (schemeStack KSpec).toSchPseudofunctor.StrongTrans
      F.toStackOver.X.toSchPseudofunctor :=
    p.point.vcomp inclMap.left
  let z : L.locus.toStackOver.X.toSchPseudofunctor.obj ⟨op KSpec⟩ :=
    (p.point.app ⟨op KSpec⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (KSpec ⟶ KSpec)) from ⟨⟨𝟙 KSpec⟩⟩)
  let y : Pseudofunctor.CoGrothendieck F.toStackOver.X.toSchPseudofunctor :=
    ⟨KSpec, (y_map.app ⟨op KSpec⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (KSpec ⟶ KSpec)) from ⟨⟨𝟙 KSpec⟩⟩)⟩
  have hy_rank : ∀ t : KSpec, (M.pullback y).rank t = s :=
    (L.mem_iff y).mp ⟨z, ⟨Iso.refl _⟩⟩
  obtain ⟨R, hR⟩ := A.isSurjective.2.2 KSpec y_map
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists (P := @Surjective) R.toBase).mp hR
  let pt : R.space.obj (op π.U) := (π.a.app (op π.U)) (𝟙 π.U)
  let c := (R.equiv (op π.U)).obj (show ULift.{u + 1} (Discrete (R.space.obj (op π.U))) from ⟨⟨pt⟩⟩)
  let h : π.U ⟶ A.U := c.fst.down.as
  let g : π.U ⟶ KSpec := c.snd.down.as
  have hg_eq : g = yoneda.preimage (π.a ≫ R.toBase) := by
    have : yoneda.preimage (π.a ≫ R.toBase) = ((π.a ≫ R.toBase).app (op π.U)) (𝟙 π.U) := by
      apply yoneda.map_injective
      rw [CategoryTheory.Functor.map_preimage, ← Yoneda.fullyFaithful_preimage]
      exact (Yoneda.fullyFaithful.map_preimage (π.a ≫ R.toBase)).symm
    rw [this]
    rfl
  have hg_surj : Function.Surjective g.base := by
    rw [hg_eq]
    exact hπ.1
  obtain ⟨t₀⟩ : Nonempty KSpec := inferInstance
  obtain ⟨w, hw⟩ := hg_surj t₀
  let φ_h : (⟨π.U, (A.map.app ⟨op π.U⟩).toFunctor.obj c.fst⟩ :
      Pseudofunctor.CoGrothendieck F.toStackOver.X.toSchPseudofunctor) ⟶ u_obj :=
    (Pseudofunctor.CoGrothendieck.map A.map).map (schemeStack_coGrothendieck_hom h)
  let φ_g : (⟨π.U, (y_map.app ⟨op π.U⟩).toFunctor.obj c.snd⟩ :
      Pseudofunctor.CoGrothendieck F.toStackOver.X.toSchPseudofunctor) ⟶ y :=
    (Pseudofunctor.CoGrothendieck.map y_map).map (schemeStack_coGrothendieck_hom g)
  let φ_iso : (⟨π.U, (A.map.app ⟨op π.U⟩).toFunctor.obj c.fst⟩ :
      Pseudofunctor.CoGrothendieck F.toStackOver.X.toSchPseudofunctor) ⟶
      ⟨π.U, (y_map.app ⟨op π.U⟩).toFunctor.obj c.snd⟩ :=
    ⟨𝟙 π.U, c.iso.hom ≫
      (F.toStackOver.X.toSchPseudofunctor.mapId ⟨op π.U⟩).inv.toNatTrans.app _⟩
  refine ⟨h w, ?_⟩
  have h1 : (M.pullback ⟨π.U, (A.map.app ⟨op π.U⟩).toFunctor.obj c.fst⟩).rank w =
      E_U.rank (h w) :=
    stackFiniteLocallyFree_rank_hom M φ_h w
  have h2 : (M.pullback ⟨π.U, (A.map.app ⟨op π.U⟩).toFunctor.obj c.fst⟩).rank w =
      (M.pullback ⟨π.U, (y_map.app ⟨op π.U⟩).toFunctor.obj c.snd⟩).rank w := by
    simpa [φ_iso] using stackFiniteLocallyFree_rank_hom M φ_iso w
  have h3 : (M.pullback ⟨π.U, (y_map.app ⟨op π.U⟩).toFunctor.obj c.snd⟩).rank w =
      (M.pullback y).rank (g w) :=
    stackFiniteLocallyFree_rank_hom M φ_g w
  exact h1.symm.trans (h2.trans (h3.trans (by rw [hw]; exact hy_rank t₀)))




end HodgeAtoms.Stack
