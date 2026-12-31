module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
  CartesianMonoidalCategory Scheme.Modules
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms.CoherentLinearizationGeneral

/-- Unit law for the transported linearization: precomposing the unit composite
for `F` with `e.hom` gives the unit composite for `E` followed by `e.hom`, by
naturality of every pullback comparison. -/
private theorem transportUnitEq
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)]
    {E F : X.Modules} (lin : CoherentLinearizationGeneral (G := G) p E) (e : E ≅ F) :
    let a := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))
    let q := (Over.forget S).map (snd G (Over.mk p))
    let u := (Over.forget S).map ((λ_ (Over.mk p)).inv ≫ (η[G] ▷ Over.mk p))
    let hua : u ≫ a = 𝟙 X := by
      change ((((λ_ (Over.mk p)).inv ≫ (η[G] ▷ Over.mk p)) ≫
          ModObj.smul (M := G) (X := Over.mk p)).left) = 𝟙 X
      rw [Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id]
      rfl
    let huq : u ≫ q = 𝟙 X := by
      change ((((λ_ (Over.mk p)).inv ≫ (η[G] ▷ Over.mk p)) ≫
        snd G (Over.mk p)).left) = 𝟙 X
      rw [Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
      rfl
    (pullbackId X).inv.app F ≫
      (pullbackCongr hua.symm).hom.app F ≫
      (pullbackComp u a).inv.app F ≫
      (pullback u).map ((pullback a).map e.inv ≫ lin.pullbackIso.hom ≫
        (pullback q).map e.hom) ≫
      (pullbackComp u q).hom.app F ≫
      (pullbackCongr huq).hom.app F ≫
      (pullbackId X).hom.app F = 𝟙 F := by
  extract_lets a q u hua huq
  have hU : (pullbackId X).inv.app E ≫
      (pullbackCongr hua.symm).hom.app E ≫
      (pullbackComp u a).inv.app E ≫
      (pullback u).map lin.pullbackIso.hom ≫
      (pullbackComp u q).hom.app E ≫
      (pullbackCongr huq).hom.app E ≫
      (pullbackId X).hom.app E = 𝟙 E := lin.unit
  have n1 := (pullbackId X).inv.naturality e.hom
  simp only [Functor.id_map] at n1
  have n2 := (pullbackCongr hua.symm).hom.naturality e.hom
  have n3 := (pullbackComp u a).inv.naturality e.hom
  simp only [Functor.comp_map] at n3
  have n4 := (pullbackComp u q).hom.naturality e.hom
  simp only [Functor.comp_map] at n4
  have n5 := (pullbackCongr huq).hom.naturality e.hom
  have n6 := (pullbackId X).hom.naturality e.hom
  simp only [Functor.id_map] at n6
  apply (cancel_epi e.hom).mp
  rw [Category.comp_id]
  simp only [Functor.map_comp, Category.assoc]
  have hm : (pullback u).map ((pullback a).map e.hom) ≫
      (pullback u).map ((pullback a).map e.inv) = 𝟙 _ := by
    rw [← Functor.map_comp, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rw [reassoc_of% n1, reassoc_of% n2, reassoc_of% n3, reassoc_of% hm,
    reassoc_of% n4, reassoc_of% n5, n6]
  exact (congrArg (· ≫ e.hom) hU).trans (Category.id_comp e.hom)

set_option backward.isDefEq.respectTransparency false in
/-- Cocycle transport over free morphisms: given the cocycle law for a map
`ψ` between pullbacks of `E`, the conjugate map for `F` satisfies the cocycle
law, by naturality of every pullback comparison. -/
private theorem transportCocycleCore {X P V : Scheme} {a q : P ⟶ X} {m b r : V ⟶ P}
    {E : X.Modules}
    {ψ : (pullback a).obj E ⟶ (pullback q).obj E}
    ⦃hma : m ≫ a = b ≫ a⦄ ⦃hbq : b ≫ q = r ≫ a⦄ ⦃hmq : m ≫ q = r ≫ q⦄
    (law : (pullbackComp m a).inv.app E ≫ (pullback m).map ψ ≫
        (pullbackComp m q).hom.app E ≫ (pullbackCongr hmq).hom.app E =
      (pullbackCongr hma).hom.app E ≫ (pullbackComp b a).inv.app E ≫
        (pullback b).map ψ ≫ (pullbackComp b q).hom.app E ≫
        (pullbackCongr hbq).hom.app E ≫ (pullbackComp r a).inv.app E ≫
        (pullback r).map ψ ≫ (pullbackComp r q).hom.app E)
    {F : X.Modules} (e : E ≅ F)
    (aY qY : P ⟶ X) (mY bY rY : V ⟶ P)
    (ha : a = aY) (hq : q = qY) (hm : m = mY) (hb : b = bY) (hr : r = rY)
    ⦃hmaY : mY ≫ aY = bY ≫ aY⦄ ⦃hbqY : bY ≫ qY = rY ≫ aY⦄ ⦃hmqY : mY ≫ qY = rY ≫ qY⦄
    {N : X.Modules} (θ : (pullback aY).obj N ⟶ (pullback qY).obj N)
    (hN : N = F)
    (hθ : HEq θ ((pullback a).map e.inv ≫ ψ ≫ (pullback q).map e.hom)) :
    (pullbackComp mY aY).inv.app N ≫ (pullback mY).map θ ≫
      (pullbackComp mY qY).hom.app N ≫ (pullbackCongr hmqY).hom.app N =
    (pullbackCongr hmaY).hom.app N ≫
      (pullbackComp bY aY).inv.app N ≫ (pullback bY).map θ ≫
      (pullbackComp bY qY).hom.app N ≫ (pullbackCongr hbqY).hom.app N ≫
      (pullbackComp rY aY).inv.app N ≫ (pullback rY).map θ ≫
      (pullbackComp rY qY).hom.app N := by
  subst ha
  subst hq
  subst hm
  subst hb
  subst hr
  subst hN
  obtain rfl := eq_of_heq hθ
  have m1 := (pullbackComp m a).inv.naturality e.hom
  simp only [Functor.comp_map] at m1
  have m2 := (pullbackComp m q).hom.naturality e.hom
  simp only [Functor.comp_map] at m2
  have m3 := (pullbackCongr hmq).hom.naturality e.hom
  have m4 := (pullbackCongr hma).hom.naturality e.hom
  have m5 := (pullbackComp b a).inv.naturality e.hom
  simp only [Functor.comp_map] at m5
  have m6 := (pullbackComp b q).hom.naturality e.hom
  simp only [Functor.comp_map] at m6
  have m7 := (pullbackCongr hbq).hom.naturality e.hom
  have m8 := (pullbackComp r a).inv.naturality e.hom
  simp only [Functor.comp_map] at m8
  have m9 := (pullbackComp r q).hom.naturality e.hom
  simp only [Functor.comp_map] at m9
  apply (cancel_epi ((pullback (m ≫ a)).map e.hom)).mp
  simp only [Functor.map_comp, Category.assoc]
  have hmM : (pullback m).map ((pullback a).map e.hom) ≫
      (pullback m).map ((pullback a).map e.inv) = 𝟙 _ := by
    rw [← Functor.map_comp, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  have hmB : (pullback b).map ((pullback a).map e.hom) ≫
      (pullback b).map ((pullback a).map e.inv) = 𝟙 _ := by
    rw [← Functor.map_comp, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  have hmR : (pullback r).map ((pullback a).map e.hom) ≫
      (pullback r).map ((pullback a).map e.inv) = 𝟙 _ := by
    rw [← Functor.map_comp, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rw [reassoc_of% m1, reassoc_of% m4, reassoc_of% m5]
  rw [reassoc_of% hmM, reassoc_of% hmB,
    reassoc_of% m2, m3, reassoc_of% m6, reassoc_of% m7, reassoc_of% m8,
    reassoc_of% hmR, m9]
  exact congrArg (· ≫ (pullback (r ≫ q)).map e.hom) law

/-- Cocycle law for the transported linearization, in the grouped form of the
linearization structure: the congruence proofs are inferred from the original
cocycle law before the target law is supplied. -/
private theorem transportCocycleEq
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)]
    {E F : X.Modules} (lin : CoherentLinearizationGeneral (G := G) p E) (e : E ≅ F) :
    let a := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))
    let q := (Over.forget S).map (snd G (Over.mk p))
    let m := (Over.forget S).map (μ[G] ▷ (Over.mk p))
    let b := (Over.forget S).map
      ((α_ G G (Over.mk p)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk p)))
    let r := (Over.forget S).map ((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ (Over.mk p)))
    ∀ ⦃hma : m ≫ a = b ≫ a⦄ ⦃hbq : b ≫ q = r ≫ a⦄ ⦃hmq : m ≫ q = r ≫ q⦄
      (φ : (pullback a).obj F ⟶ (pullback q).obj F),
      HEq φ ((pullback a).map e.inv ≫ lin.pullbackIso.hom ≫ (pullback q).map e.hom) →
    (pullbackComp m a).inv.app F ≫
      (pullback m).map φ ≫
      (pullbackComp m q).hom.app F ≫
      (pullbackCongr hmq).hom.app F =
    (pullbackCongr hma).hom.app F ≫
      (pullbackComp b a).inv.app F ≫
      (pullback b).map φ ≫
      (pullbackComp b q).hom.app F ≫
      (pullbackCongr hbq).hom.app F ≫
      (pullbackComp r a).inv.app F ≫
      (pullback r).map φ ≫
      (pullbackComp r q).hom.app F := by
  intro a q m b r hma hbq hmq φ hφ
  have transfer := transportCocycleCore (F := F) lin.cocycle
  exact transfer e a q m b r rfl rfl rfl rfl rfl φ rfl hφ

set_option backward.isDefEq.respectTransparency false in
/-- Transport of a coherent linearization along an isomorphism of sheaves: the
transported linearization's isomorphism is the conjugate of the original one by
the pullbacks of the isomorphism and its inverse. -/
@[blueprint "linearization_transport"]
theorem exists_transport
    {S : Scheme} {G : Over S} [GrpObj G] {X : Scheme} (p : X ⟶ S)
    [ModObj G (Over.mk p)]
    {E F : X.Modules} (lin : CoherentLinearizationGeneral (G := G) p E) (e : E ≅ F) :
    ∃ lin' : CoherentLinearizationGeneral (G := G) p F,
      lin'.pullbackIso.hom =
        (Scheme.Modules.pullback (ModObj.smul (M := G) (X := Over.mk p)).left).map e.inv ≫
          lin.pullbackIso.hom ≫
          (Scheme.Modules.pullback (snd G (Over.mk p)).left).map e.hom := by
  have hq : (pullback (snd G (Over.mk p)).left).map e.hom ≫
      (pullback (snd G (Over.mk p)).left).map e.inv = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  have hq' : (pullback (snd G (Over.mk p)).left).map e.inv ≫
      (pullback (snd G (Over.mk p)).left).map e.hom = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  have ha : (pullback (ModObj.smul (M := G) (X := Over.mk p)).left).map e.inv ≫
      (pullback (ModObj.smul (M := G) (X := Over.mk p)).left).map e.hom = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  have ha' : (pullback (ModObj.smul (M := G) (X := Over.mk p)).left).map e.hom ≫
      (pullback (ModObj.smul (M := G) (X := Over.mk p)).left).map e.inv = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  have hlin : lin.pullbackIso.hom ≫ lin.pullbackIso.inv = 𝟙 _ := Iso.hom_inv_id _
  have hlin' : lin.pullbackIso.inv ≫ lin.pullbackIso.hom = 𝟙 _ := Iso.inv_hom_id _
  have hΦhom : ((pullback (ModObj.smul (M := G) (X := Over.mk p)).left).map e.inv ≫
        lin.pullbackIso.hom ≫
        (pullback (snd G (Over.mk p)).left).map e.hom) ≫
      ((pullback (snd G (Over.mk p)).left).map e.inv ≫
        lin.pullbackIso.inv ≫
        (pullback (ModObj.smul (M := G) (X := Over.mk p)).left).map e.hom) = 𝟙 _ := by
    rw [Category.assoc, Category.assoc, reassoc_of% hq, reassoc_of% hlin, ha]
  have hΦinv : ((pullback (snd G (Over.mk p)).left).map e.inv ≫
        lin.pullbackIso.inv ≫
        (pullback (ModObj.smul (M := G) (X := Over.mk p)).left).map e.hom) ≫
      ((pullback (ModObj.smul (M := G) (X := Over.mk p)).left).map e.inv ≫
        lin.pullbackIso.hom ≫
        (pullback (snd G (Over.mk p)).left).map e.hom) = 𝟙 _ := by
    rw [Category.assoc, Category.assoc, reassoc_of% ha', reassoc_of% hlin', hq']
  refine ⟨{ pullbackIso := Iso.mk
                ((pullback (ModObj.smul (M := G) (X := Over.mk p)).left).map e.inv ≫
                  lin.pullbackIso.hom ≫
                  (pullback (snd G (Over.mk p)).left).map e.hom)
                ((pullback (snd G (Over.mk p)).left).map e.inv ≫
                  lin.pullbackIso.inv ≫
                  (pullback (ModObj.smul (M := G) (X := Over.mk p)).left).map e.hom)
                hΦhom hΦinv,
             isCoherent := ?_, unit := ?_, cocycle := ?_ }, rfl⟩
  · letI := lin.isCoherent
    exact SheafOfModules.IsCoherent.of_iso e
  · exact transportUnitEq p lin e
  · exact transportCocycleEq p lin e _ (HEq.refl _)

end HodgeAtoms.CoherentLinearizationGeneral
