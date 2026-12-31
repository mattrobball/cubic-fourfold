module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.descended_moving_bundle.vertical_data
import HodgeAtoms.Nodes.def.section_elements_precomp.api
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
variable {W : StackInGroupoids.{u}} {hW : IsDeligneMumford W}
    {r : ℕ} {Q : StackFiniteLocallyFreeModule W}
    (D : AlgebraicVectorBundleTotalSpaceZeroSection W hW r Q)
set_option backward.isDefEq.respectTransparency false

theorem verticalPullbackZero {y' y : D.total.toSchPseudofunctor.CoGrothendieck} (b : y' ⟶ y) :
    let V := Q.pullback ((map D.proj).obj y)
    (Scheme.Modules.pullback b.base).map ((Scheme.Modules.unitHomEquivTop V.obj).symm
      (verticalSection D y)) = 0 ↔
    D.universal.1 (op y') = (0 : Q.carrier.val.obj (op ((map D.proj).obj y'))) := by
  intro V
  let x := (map D.proj).obj y'
  let k := (map D.proj).map b
  let e : (Scheme.Modules.pullback b.base).obj V.obj ≅ (Q.pullback x).obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj k.base V).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree x.base).ι.mapIso (stackFiniteLocallyFree_trans Q k)
  let s := verticalSection D y
  let t := Scheme.Hom.pullbackSections b.base V.obj ⊤ s
  have ht : e.hom.app ⊤ t = verticalSection D y' := verticalSection_naturality D b
  have hv : verticalSection D y' = 0 ↔
      D.universal.1 (op y') = (0 : Q.carrier.val.obj (op x)) := by
    let i := (Scheme.Modules.pullbackId x.base).app (Q.pullback x).obj
    let j := Q.pullbackIso x
    let o := op (Over.mk (𝟙 x))
    change i.hom.app ⊤ (j.hom.app o (D.universal.1 (op y'))) = 0 ↔ _
    constructor
    · intro h
      have r := congrArg (fun a => Scheme.Modules.Hom.app a ⊤ (j.hom.app o (D.universal.1 (op y')))) i.hom_inv_id
      have p : j.hom.app o (D.universal.1 (op y')) = 0 :=
        r.symm.trans ((congrArg (fun z => i.inv.app ⊤ z) h).trans (map_zero _))
      exact (congrArg (fun a => a.app o (D.universal.1 (op y'))) j.hom_inv_id).symm.trans
        ((congrArg (fun z => j.inv.app o z) p).trans (map_zero _))
    · intro h
      exact (congrArg (fun z => i.hom.app ⊤ (j.hom.app o z)) h).trans
        ((congrArg (fun z => i.hom.app ⊤ z) (map_zero (j.hom.app o).hom)).trans (map_zero _))
  have he : t = 0 ↔ e.hom.app ⊤ t = 0 := by
    constructor
    · intro h
      exact (congrArg (fun z => e.hom.app ⊤ z) h).trans (map_zero _)
    · intro h
      exact (congrArg (fun a => Scheme.Modules.Hom.app a ⊤ t) e.hom_inv_id).symm.trans
        ((congrArg (fun z => e.inv.app ⊤ z) h).trans (map_zero _))
  rw [← hv, ← ht, ← he]
  let M := (Scheme.Modules.pullback b.base).obj V.obj
  have hh := Scheme.Modules.unitHomEquivTop_symm_pullbackSections b.base V.obj s
  erw [← cancel_epi (Scheme.Modules.pullbackObjUnitIso b.base).inv, Limits.comp_zero, ← hh]
  exact (Scheme.Modules.unitHomEquivTop M).symm_apply_eq.trans
    (by rw [Scheme.Modules.unitHomEquivTop_zero])

theorem verticalZeroLift (y : D.total.toSchPseudofunctor.CoGrothendieck)
    (h : D.universal.1 (op y) = (0 : Q.carrier.val.obj (op ((map D.proj).obj y)))) :
    ∃ m : (map D.zero).obj ((map D.proj).obj y) ⟶ y, m.base = 𝟙 y.base := by
  let F := Q.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  let z := (map D.zero).obj ((map D.proj).obj y)
  have hz : (map D.proj).obj z = (map D.proj).obj y :=
    (congrArg (fun q => (map q).obj ((map D.proj).obj y)) D.proj_zero).trans
      (Functor.congr_obj (Pseudofunctor.CoGrothendieck.map_id_eq W.toSchPseudofunctor) _)
  have hr := D.represents
  rw [sectionElementsPrecomp_def] at hr
  let L : D.total.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ F.Elements :=
    { obj := fun c => F.elementsMk ((map D.proj).op.obj c) (D.universal.1 c)
      map := fun a => Functor.Elements.homMk ((map D.proj).op.map a) (D.universal.2 a) }
  have : L.IsEquivalence := hr
  have ho : ∀ {c d : W.toSchPseudofunctor.CoGrothendieck} (e : c = d) (s : F.obj (op c)) (t : F.obj (op d)),
      s = (0 : Q.carrier.val.obj (op c)) → t = (0 : Q.carrier.val.obj (op d)) →
      ∃ m : F.elementsMk (op d) t ⟶ F.elementsMk (op c) s,
        m.hom.unop.base = eqToHom (congrArg (fun x => x.base) e) := by
    rintro c _ rfl s t rfl rfl
    exact ⟨𝟙 _, rfl⟩
  obtain ⟨m, hm⟩ := ho hz _ _ (D.zero_universal ((map D.proj).obj y)) h
  obtain ⟨θ, hθ⟩ := L.map_surjective (X := op y) (Y := op z) m
  exact ⟨θ.unop, (congrArg (fun q => q.hom.unop.base) hθ).trans hm⟩

theorem verticalZeroTest (A : ClosedBaseChangeChart D.zero) (S : Scheme.{u}) (g : S ⟶ A.T) :
    let y := schemePointObject A.t
    let V := Q.pullback ((map D.proj).obj y)
    (Scheme.Modules.pullback g).map ((Scheme.Modules.unitHomEquivTop V.obj).symm (verticalSection D y)) = 0 ↔
      ∃ k : S ⟶ A.u.base, k ≫ A.immersion = g := by
  intro y V
  constructor
  · intro h
    let z : D.total.toSchPseudofunctor.CoGrothendieck :=
      ⟨S, (D.total.toSchPseudofunctor.map (Quiver.Hom.toLoc (op g))).toFunctor.obj y.fiber⟩
    let b : z ⟶ y := ⟨g, 𝟙 _⟩
    obtain ⟨m,hm⟩ := verticalZeroLift D z ((verticalPullbackZero D b).mp h)
    let t := A.cartesian.some
    let c : CategoryTheory.CostructuredArrow (map D.zero) (schemePointObject A.t) :=
      CategoryTheory.CostructuredArrow.mk (m ≫ b)
    refine ⟨(t.from c).left.base, ?_⟩
    have eq := congrArg (fun a => a.base) (t.from c).w
    change (t.from c).left.base ≫ A.immersion = m.base ≫ g at eq
    exact eq.trans (by rw [hm]; exact Category.id_comp _)
  · rintro ⟨k,rfl⟩
    let z : W.toSchPseudofunctor.CoGrothendieck :=
      ⟨S, (W.toSchPseudofunctor.map (Quiver.Hom.toLoc (op k))).toFunctor.obj A.u.fiber⟩
    let a : z ⟶ A.u := ⟨k, 𝟙 _⟩
    exact (verticalPullbackZero D ((map D.zero).map a ≫ A.arrow)).mpr (D.zero_universal z)
end HodgeAtoms.Stack
