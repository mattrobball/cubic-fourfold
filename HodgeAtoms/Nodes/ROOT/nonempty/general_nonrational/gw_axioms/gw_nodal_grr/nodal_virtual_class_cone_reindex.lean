module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_bundle_chart_iso

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The chart formula holds for every lift of the cone projection. In
particular one may use the lift supplied by the Cartesian square of the cone. -/
theorem bundleChartMorphism_of_normalCone_arrow {S : Scheme.{u}} {W : StackOver S}
    {hW : IsDeligneMumford W.X} (hsep : dmFiniteTypeProperStacks.IsSeparatedStack W)
    {d : ℕ} {E : StackFiniteLocallyFreeModule W.X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW d E)
    {P : Scheme.{u}} [IsAffine P] {u : W.X.toSchPseudofunctor.CoGrothendieck}
    (i : u.base ⟶ P) [AlgebraicGeometry.IsClosedImmersion i]
    {yf : V.total.toSchPseudofunctor.obj ⟨op (Over.mk i.normalConeToBase).left⟩}
    (a b : (map V.proj).obj (⟨(Over.mk i.normalConeToBase).left, yf⟩ :
      V.total.toSchPseudofunctor.CoGrothendieck) ⟶ u)
    (ha : a.base = i.normalConeToBase) (hb : b.base = i.normalConeToBase)
    (q : (E.pullback u).dual.obj ≅ i.conormal.obj)
    (hmap : (Over.isoMk (Iso.refl (Over.mk i.normalConeToBase).left)
        ((Category.id_comp a.base).trans ha) :
        Over.mk i.normalConeToBase ≅ Over.mk a.base).hom ≫
        bundleChartMorphism V a = normalConeToTotalSpace i (E.pullback u) q.hom) :
    ∃ q' : (E.pullback u).dual.obj ≅ i.conormal.obj,
      (Over.isoMk (Iso.refl (Over.mk i.normalConeToBase).left)
        ((Category.id_comp b.base).trans hb) :
        Over.mk i.normalConeToBase ≅ Over.mk b.base).hom ≫
        bundleChartMorphism V b = normalConeToTotalSpace i (E.pullback u) q'.hom := by
  let y : V.total.toSchPseudofunctor.CoGrothendieck :=
    ⟨(Over.mk i.normalConeToBase).left, yf⟩
  have transport {X Y : Scheme.{u}} (f : X ⟶ Y) :
      f = eqToHom (Eq.refl X) ≫ f ≫ eqToHom (Eq.refl Y) := by
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  obtain ⟨δ, hδ, h⟩ := exists_aut_of_normalCone_arrows W hW hsep i u (Eq.refl u.base)
    ((map V.proj).obj y) (Eq.refl i.normalCone) b a
    (hb.trans (transport i.normalConeToBase)) (ha.trans (transport i.normalConeToBase))
  subst b
  exact bundleChartMorphism_comp_verticalAut V i a ha q hmap δ hδ

/-- The isomorphism comparing the chart sections can be chosen for any
vertical comparison of their projections and any lift of the first projection. -/
theorem exists_unique_chartIso_of_vertical_comparison {S : Scheme.{u}} {W W' : StackOver S}
    {hZ : IsDeligneMumford W.X} {hZ' : IsDeligneMumford W'.X} {d : ℕ}
    (hsep : dmFiniteTypeProperStacks.IsSeparatedStack W)
    (hsep' : dmFiniteTypeProperStacks.IsSeparatedStack W')
    (e : StackInGroupoids.Hom W.X W'.X)
    {E : StackFiniteLocallyFreeModule W.X} {E' : StackFiniteLocallyFreeModule W'.X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection W.X hZ d E)
    (V' : AlgebraicVectorBundleTotalSpaceZeroSection W'.X hZ' d E')
    {P : Scheme.{u}} [IsAffine P] {u : W.X.toSchPseudofunctor.CoGrothendieck}
    (i : u.base ⟶ P) [AlgebraicGeometry.IsClosedImmersion i]
    {yf : V.total.toSchPseudofunctor.obj ⟨op (Over.mk i.normalConeToBase).left⟩}
    {y'f : V'.total.toSchPseudofunctor.obj ⟨op (Over.mk i.normalConeToBase).left⟩}
    (a : (map V.proj).obj (⟨(Over.mk i.normalConeToBase).left, yf⟩ :
      V.total.toSchPseudofunctor.CoGrothendieck) ⟶ u)
    (ha : a.base = i.normalConeToBase)
    (b : (map V'.proj).obj (⟨(Over.mk i.normalConeToBase).left, y'f⟩ :
      V'.total.toSchPseudofunctor.CoGrothendieck) ⟶ (map e).obj u)
    (hb : b.base = i.normalConeToBase)
    (a₀ : (map V.proj).obj (⟨(Over.mk i.normalConeToBase).left, yf⟩ :
      V.total.toSchPseudofunctor.CoGrothendieck) ⟶ u)
    (ha₀ : a₀.base = i.normalConeToBase)
    (θ : (map e).obj ((map V.proj).obj (⟨(Over.mk i.normalConeToBase).left, yf⟩ :
      V.total.toSchPseudofunctor.CoGrothendieck)) ≅
      (map V'.proj).obj (⟨(Over.mk i.normalConeToBase).left, y'f⟩ :
        V'.total.toSchPseudofunctor.CoGrothendieck))
    (hθ_base : θ.hom.base = 𝟙 (Over.mk i.normalConeToBase).left)
    (q : (E.pullback u).dual.obj ≅ i.conormal.obj)
    (q' : (E'.pullback ((map e).obj u)).dual.obj ≅ i.conormal.obj)
    (hmap : (Over.isoMk (Iso.refl (Over.mk i.normalConeToBase).left)
        ((Category.id_comp a.base).trans ha) :
        Over.mk i.normalConeToBase ≅ Over.mk a.base).hom ≫
        bundleChartMorphism V a =
      normalConeToTotalSpace i (E.pullback u) q.hom)
    (hmap' : (Over.isoMk (Iso.refl (Over.mk i.normalConeToBase).left)
        ((Category.id_comp b.base).trans hb) :
        Over.mk i.normalConeToBase ≅ Over.mk b.base).hom ≫
        bundleChartMorphism V' b =
      normalConeToTotalSpace i (E'.pullback ((map e).obj u)) q'.hom) :
    let y : V.total.toSchPseudofunctor.CoGrothendieck := ⟨(Over.mk i.normalConeToBase).left, yf⟩
    let y' : V'.total.toSchPseudofunctor.CoGrothendieck := ⟨(Over.mk i.normalConeToBase).left, y'f⟩
    ∃ ψ : E.pullback u ≅ E'.pullback ((map e).obj u),
      chartSectionTransfer e E E' a₀ ψ.hom (V.universal.1 (op y)) =
        (E'.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map θ.hom.op
          (V'.universal.1 (op y')) ∧
      ∀ ψ' : E.pullback u ⟶ E'.pullback ((map e).obj u),
        chartSectionTransfer e E E' a₀ ψ' (V.universal.1 (op y)) =
          (E'.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map θ.hom.op
            (V'.universal.1 (op y')) →
        ψ' = ψ.hom := by
  obtain ⟨q₀, h₀⟩ := bundleChartMorphism_of_normalCone_arrow (W := W) (u := u) (yf := yf) hsep V i
    a a₀ ha ha₀ q hmap
  let b₀ := θ.inv ≫ (map e).map a₀
  have hb₀ : b₀.base = i.normalConeToBase := by
    have h : θ.hom.base ≫ θ.inv.base = 𝟙 _ := congrArg (fun f => f.base) θ.hom_inv_id
    rw [hθ_base] at h
    have hi : θ.inv.base = 𝟙 (Over.mk i.normalConeToBase).left :=
      (Category.id_comp θ.inv.base).symm.trans h
    exact (congrArg (fun m => m ≫ a₀.base) hi).trans ((Category.id_comp a₀.base).trans ha₀)
  obtain ⟨q₁, h₁⟩ := @bundleChartMorphism_of_normalCone_arrow S W' hZ' hsep' d E' V'
    P inferInstance ((map e).obj u) i (show AlgebraicGeometry.IsClosedImmersion i from inferInstance) y'f
    b b₀ hb hb₀ q' hmap'
  exact exists_unique_chartIso_of_normalCone (u := u) (yf := yf) (y'f := y'f) e V V' i a₀ ha₀ b₀ hb₀ θ.hom hθ_base
    (θ.hom_inv_id_assoc _) q₀ q₁ h₀ h₁

end HodgeAtoms.Stack
