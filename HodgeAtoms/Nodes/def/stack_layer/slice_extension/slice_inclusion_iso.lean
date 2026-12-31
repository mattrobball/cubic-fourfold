module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g

/-! # Isomorphisms of maps along slice inclusions -/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

universe w

set_option backward.isDefEq.respectTransparency false

/-- Any two strong transformations satisfying `IsSliceInclusion` for the same slice
pseudofunctor are isomorphic. -/
def isoOfIsSliceInclusion {S : Scheme.{0}}
    {Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1}}
    {i₁ i₂ : Q ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension Q)}
    (hi₁ : IsSliceInclusion.{1, 0, w, 1} Q i₁)
    (hi₂ : IsSliceInclusion.{1, 0, w, 1} Q i₂) :
    i₁ ≅ i₂ :=
  Pseudofunctor.StrongTrans.isoMk
    (fun t => Cat.Hom.isoMk (eqToIso ((hi₁.choose t.as.unop).trans (hi₂.choose t.as.unop).symm)))
    (by
      intro a b f
      apply Cat.Hom₂.ext
      ext x
      have hspec₁ := hi₁.choose_spec (c := a.as.unop.hom) (c' := b.as.unop.hom) f.as.unop x
      have hspec₂ := hi₂.choose_spec (c := a.as.unop.hom) (c' := b.as.unop.hom) f.as.unop x
      have heq : ∀ {A B : Type 1} [Category.{w} A] [Category.{w} B] {F₁ F₂ : A ⥤ B}
          (h : F₁ = F₂) (z : A),
          (eqToIso h).hom.app z = eqToHom (congrArg (fun F => F.obj z) h) := by
        rintro _ _ _ _ _ _ rfl _; rfl
      have hcomp :
          (eqToIso ((hi₁.choose a.as.unop).trans (hi₂.choose a.as.unop).symm)).hom.app x =
            eqToHom (congrArg (fun F => F.obj x) (hi₁.choose a.as.unop)) ≫
            eqToHom (congrArg (fun F => F.obj x) (hi₂.choose a.as.unop).symm) := by
        rw [heq, eqToHom_trans]
      have hcomp' :
          (eqToIso ((hi₁.choose b.as.unop).trans (hi₂.choose b.as.unop).symm)).hom.app
              ((Q.map f).toFunctor.obj x) =
            eqToHom (congrArg (fun F => F.obj ((Q.map f).toFunctor.obj x)) (hi₁.choose b.as.unop)) ≫
            eqToHom (congrArg (fun F => F.obj ((Q.map f).toFunctor.obj x)) (hi₂.choose b.as.unop).symm) := by
        rw [heq, eqToHom_trans]
      change (eqToIso ((hi₁.choose b.as.unop).trans (hi₂.choose b.as.unop).symm)).hom.app
          ((Q.map f).toFunctor.obj x) ≫ (i₂.naturality f).hom.toNatTrans.app x =
        (i₁.naturality f).hom.toNatTrans.app x ≫
          ((sliceExtension Q).map f.as.unop.left.op.toLoc).toFunctor.map
            ((eqToIso ((hi₁.choose a.as.unop).trans (hi₂.choose a.as.unop).symm)).hom.app x)
      rw [hcomp, hcomp']
      erw [hspec₁, hspec₂]
      simp only [Category.assoc, CategoryTheory.Functor.map_comp]
      rw [← Category.assoc (eqToHom (congrArg (fun F => F.obj ((Q.map f).toFunctor.obj x))
        (hi₂.choose b.as.unop).symm)), eqToHom_trans, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (((sliceExtension Q).map f.as.unop.left.op.toLoc).toFunctor.map
        (eqToHom (congrArg (fun F => F.obj x) (hi₁.choose a.as.unop).symm))),
        ← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
        CategoryTheory.Functor.map_id, Category.id_comp])

/-- Two strong transformations out of `sliceExtension Q` that become isomorphic after
restriction along a slice inclusion are already isomorphic. -/
def strongTransIsoOfSliceRestriction {S : Scheme.{0}}
    {Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1}}
    {Z : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{w, 1}}
    {i : Q ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension Q)}
    (hi : IsSliceInclusion.{1, 0, w, 1} Q i)
    {f₁ f₂ : sliceExtension Q ⟶ Z}
    (η : i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft f₁ ≅
      i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft f₂) :
    f₁ ≅ f₂ := by
  let abs := (Over.forget S).op.toPseudofunctor
  let ηApp (U : Over S) (q : Q.obj ⟨op U⟩) :
      (f₁.app ⟨op U.left⟩).toFunctor.obj ((inclFibre (F := Q) U.left U.hom).obj q) ≅
        (f₂.app ⟨op U.left⟩).toFunctor.obj ((inclFibre (F := Q) U.left U.hom).obj q) :=
    (f₁.app ⟨op U.left⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun F => F.obj q) (hi.choose U).symm)) ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η ⟨op U⟩)).app q ≪≫
      (f₂.app ⟨op U.left⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun F => F.obj q) (hi.choose U)))
  have hηApp_nat : ∀ (U : Over S) {q₁ q₂ : Q.obj ⟨op U⟩} (u : q₁ ⟶ q₂),
      (f₁.app ⟨op U.left⟩).toFunctor.map ((inclFibre (F := Q) U.left U.hom).map u) ≫
        (ηApp U q₂).hom =
      (ηApp U q₁).hom ≫
        (f₂.app ⟨op U.left⟩).toFunctor.map ((inclFibre (F := Q) U.left U.hom).map u) := by
    intro U q₁ q₂ u
    have h1 := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η ⟨op U⟩)).hom).naturality u
    have heqF : ∀ {A B : Type 1} [Category.{w} A] [Category.{w} B] {F₁ F₂ : A ⥤ B}
        (h : F₁ = F₂) {x y : A} (m : x ⟶ y),
        F₁.map m ≫ eqToHom (congrArg (fun F => F.obj y) h) =
          eqToHom (congrArg (fun F => F.obj x) h) ≫ F₂.map m := by
      rintro _ _ _ _ _ _ rfl _ _ _; simp
    dsimp only [ηApp, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
    simp only [Category.assoc]
    rw [← Category.assoc ((f₁.app ⟨op U.left⟩).toFunctor.map ((inclFibre (F := Q) U.left U.hom).map u)),
      ← CategoryTheory.Functor.map_comp]
    erw [heqF (hi.choose U).symm u]
    rw [CategoryTheory.Functor.map_comp, Category.assoc]
    rw [← Category.assoc ((f₁.app ⟨op U.left⟩).toFunctor.map ((i.app ⟨op U⟩).toFunctor.map u))]
    erw [h1]
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp]
    erw [← heqF (hi.choose U) u]
    rw [CategoryTheory.Functor.map_comp]
    rfl
  let objIso (T : Scheme.{0}) (a : (sliceExtension Q).obj ⟨op T⟩) :
      (f₁.app ⟨op T⟩).toFunctor.obj a ≅ (f₂.app ⟨op T⟩).toFunctor.obj a :=
    let g := SliceExtension.g a
    let q : Q.obj ⟨op (Over.mk g)⟩ := (SliceExtension.base_eq a).symm ▸ a.1.fiber
    let hmk : (inclFibre (F := Q) T g).obj q = a := SliceExtension.mk_eta a
    (f₁.app ⟨op T⟩).toFunctor.mapIso (eqToIso hmk.symm) ≪≫
      ηApp (Over.mk g) q ≪≫
      (f₂.app ⟨op T⟩).toFunctor.mapIso (eqToIso hmk)
  have hobjIso_mk : ∀ (T : Scheme.{0}) (g : T ⟶ S) (q : Q.obj ⟨op (Over.mk g)⟩),
      objIso T ((inclFibre (F := Q) T g).obj q) = ηApp (Over.mk g) q := by
    intro T g q
    apply Iso.ext
    dsimp only [objIso, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
    change (f₁.app ⟨op T⟩).toFunctor.map (eqToHom rfl) ≫ (ηApp (Over.mk g) q).hom ≫
        (f₂.app ⟨op T⟩).toFunctor.map (eqToHom rfl) = _
    simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
    exact Category.comp_id _
  have hobjIso_nat : ∀ (T : Scheme.{0}) {a b : (sliceExtension Q).obj ⟨op T⟩} (φ : a ⟶ b),
      (f₁.app ⟨op T⟩).toFunctor.map φ ≫ (objIso T b).hom =
        (objIso T a).hom ≫ (f₂.app ⟨op T⟩).toFunctor.map φ := by
    intro T a b φ
    have hg : SliceExtension.g a = SliceExtension.g b := by
      have hlift : ∀ {x y : (totalProj Q).Fiber T} (ψ : x ⟶ y),
          SliceExtension.g x = SliceExtension.g y := by
        rintro ⟨⟨⟨Tx, _, gx⟩, qx⟩, hTx⟩ ⟨⟨⟨Ty, _, gy⟩, qy⟩, hTy⟩ ψ
        change Tx = T at hTx; change Ty = T at hTy
        subst hTx; subst hTy
        have hbase : ψ.1.base.left = 𝟙 _ := by
          have : (totalProj Q).IsHomLift (𝟙 Ty) ψ.1 := ψ.2
          have := IsHomLift.fac' (totalProj Q) (𝟙 Ty) ψ.1
          simpa [totalProj, Pseudofunctor.CoGrothendieck.forget] using this
        have hw : ψ.1.base.left ≫ gy = gx := ψ.1.base.w
        rw [hbase, Category.id_comp] at hw
        exact hw.symm
      exact hlift φ
    have key : ∀ (g : T ⟶ S) (qa qb : Q.obj ⟨op (Over.mk g)⟩)
        (a' b' : (sliceExtension Q).obj ⟨op T⟩)
        (ha' : (inclFibre (F := Q) T g).obj qa = a')
        (hb' : (inclFibre (F := Q) T g).obj qb = b')
        (ψ : a' ⟶ b'),
        (f₁.app ⟨op T⟩).toFunctor.map ψ ≫ (objIso T b').hom =
          (objIso T a').hom ≫ (f₂.app ⟨op T⟩).toFunctor.map ψ := by
      rintro g qa qb _ _ rfl rfl ψ
      obtain ⟨u, hu⟩ := (inclFibre_full (F := Q) T g).map_surjective ψ
      rw [← hu, hobjIso_mk, hobjIso_mk]
      exact hηApp_nat (Over.mk g) u
    have hqb : ∀ {ga gb : T ⟶ S} (h : ga = gb) (b' : (totalProj Q).Fiber T)
        (hb' : SliceExtension.g b' = gb),
        ∃ qb : Q.obj ⟨op (Over.mk ga)⟩, (inclFibre (F := Q) T ga).obj qb = b' := by
      rintro ga _ rfl b' hb'
      refine ⟨hb' ▸ ((SliceExtension.base_eq b').symm ▸ b'.1.fiber), ?_⟩
      cases hb'
      exact SliceExtension.mk_eta b'
    obtain ⟨qb, hqb⟩ := hqb hg b rfl
    exact key (SliceExtension.g a) ((SliceExtension.base_eq a).symm ▸ a.1.fiber) qb a b
      (SliceExtension.mk_eta a) hqb φ
  refine Pseudofunctor.StrongTrans.isoMk
    (fun T => Cat.Hom.isoMk (NatIso.ofComponents (objIso T.as.unop)
      (fun φ => hobjIso_nat T.as.unop φ)))
    (fun {T₁ T₂} h => by
      apply Cat.Hom₂.ext
      ext a
      cases T₁ with | mk T₁ =>
      cases T₂ with | mk T₂ =>
      cases T₁ with | op T =>
      cases T₂ with | op T' =>
      cases h with | mk h =>
      cases h with | op u =>
      suffices hmain : ∀ (g : T ⟶ S) (q : Q.obj ⟨op (Over.mk g)⟩),
          (objIso T' (((sliceExtension Q).map u.op.toLoc).toFunctor.obj ((inclFibre (F := Q) T g).obj q))).hom ≫
            (f₂.naturality u.op.toLoc).hom.toNatTrans.app ((inclFibre (F := Q) T g).obj q) =
          (f₁.naturality u.op.toLoc).hom.toNatTrans.app ((inclFibre (F := Q) T g).obj q) ≫
            (Z.map u.op.toLoc).toFunctor.map (objIso T ((inclFibre (F := Q) T g).obj q)).hom by
        have ha : (inclFibre (F := Q) T (SliceExtension.g a)).obj
            ((SliceExtension.base_eq a).symm ▸ a.1.fiber) = a := SliceExtension.mk_eta a
        have hstep := hmain (SliceExtension.g a) ((SliceExtension.base_eq a).symm ▸ a.1.fiber)
        have hgen : ∀ (x y : (sliceExtension Q).obj ⟨op T⟩) (hxy : x = y),
            ((objIso T' (((sliceExtension Q).map u.op.toLoc).toFunctor.obj x)).hom ≫
              (f₂.naturality u.op.toLoc).hom.toNatTrans.app x =
            (f₁.naturality u.op.toLoc).hom.toNatTrans.app x ≫
              (Z.map u.op.toLoc).toFunctor.map (objIso T x).hom) →
            ((objIso T' (((sliceExtension Q).map u.op.toLoc).toFunctor.obj y)).hom ≫
              (f₂.naturality u.op.toLoc).hom.toNatTrans.app y =
            (f₁.naturality u.op.toLoc).hom.toNatTrans.app y ≫
              (Z.map u.op.toLoc).toFunctor.map (objIso T y).hom) := by
          rintro x _ rfl hx; exact hx
        exact hgen _ a ha hstep
      intro g q
      let f_over : Over.mk (u ≫ g) ⟶ Over.mk g := Over.homMk u rfl
      have hmod := congrArg (fun m => m.toNatTrans.app q) (η.hom.as.naturality f_over.op.toLoc)
      have hspec := hi.choose_spec f_over q
      have hObj1 := hobjIso_mk T g q
      have hObj2 := hobjIso_mk T' (u ≫ g) ((Q.map f_over.op.toLoc).toFunctor.obj q)
      let hisoP : (inclFibre (F := Q) T' (u ≫ g)).obj ((Q.map f_over.op.toLoc).toFunctor.obj q) ≅
          ((sliceExtension Q).map u.op.toLoc).toFunctor.obj ((inclFibre (F := Q) T g).obj q) :=
        isoP (F := Q) f_over q
      have hnatP := hobjIso_nat T' hisoP.hom
      have hmod' :
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η ⟨op (Over.mk (u ≫ g))⟩)).hom.app
              ((Q.map f_over.op.toLoc).toFunctor.obj q)) ≫
            ((i ≫ abs.whiskerLeft f₂).naturality f_over.op.toLoc).hom.toNatTrans.app q =
          ((i ≫ abs.whiskerLeft f₁).naturality f_over.op.toLoc).hom.toNatTrans.app q ≫
            (Z.map u.op.toLoc).toFunctor.map
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η ⟨op (Over.mk g)⟩)).hom.app q) := by
        rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hmod
        rw [Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_hom,
          Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        exact hmod
      have hcompNat : ∀ (f : sliceExtension Q ⟶ Z),
          ((i ≫ abs.whiskerLeft f).naturality f_over.op.toLoc).hom.toNatTrans.app q =
            (f.app ⟨op T'⟩).toFunctor.map ((i.naturality f_over.op.toLoc).hom.toNatTrans.app q) ≫
              (f.naturality u.op.toLoc).hom.toNatTrans.app ((i.app ⟨op (Over.mk g)⟩).toFunctor.obj q) := by
        intro f
        change ((i.vcomp (abs.whiskerLeft f)).naturality f_over.op.toLoc).hom.toNatTrans.app q = _
        simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
          Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
          Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
        simp [abs]
        rfl
      rw [hcompNat f₁, hcompNat f₂] at hmod'
      erw [hspec] at hmod'
      let rAbs := ((sliceExtension Q).map u.op.toLoc).toFunctor
      let eqT := eqToHom (congrArg (fun F => F.obj q) (hi.choose (Over.mk g)))
      let eqTinv := eqToHom (congrArg (fun F => F.obj q) (hi.choose (Over.mk g)).symm)
      let eqT' := eqToHom (congrArg (fun F => F.obj ((Q.map f_over.op.toLoc).toFunctor.obj q))
        (hi.choose (Over.mk (u ≫ g))))
      let eqT'inv := eqToHom (congrArg (fun F => F.obj ((Q.map f_over.op.toLoc).toFunctor.obj q))
        (hi.choose (Over.mk (u ≫ g))).symm)
      have hnat1 : (f₁.app ⟨op T'⟩).toFunctor.map (rAbs.map eqT) ≫
          (f₁.naturality u.op.toLoc).hom.toNatTrans.app ((inclFibre (F := Q) T g).obj q) =
        (f₁.naturality u.op.toLoc).hom.toNatTrans.app ((i.app ⟨op (Over.mk g)⟩).toFunctor.obj q) ≫
          (Z.map u.op.toLoc).toFunctor.map ((f₁.app ⟨op T⟩).toFunctor.map eqT) :=
        (f₁.naturality u.op.toLoc).hom.toNatTrans.naturality eqT
      have hnat2 : (f₂.app ⟨op T'⟩).toFunctor.map (rAbs.map eqT) ≫
          (f₂.naturality u.op.toLoc).hom.toNatTrans.app ((inclFibre (F := Q) T g).obj q) =
        (f₂.naturality u.op.toLoc).hom.toNatTrans.app ((i.app ⟨op (Over.mk g)⟩).toFunctor.obj q) ≫
          (Z.map u.op.toLoc).toFunctor.map ((f₂.app ⟨op T⟩).toFunctor.map eqT) :=
        (f₂.naturality u.op.toLoc).hom.toNatTrans.naturality eqT
      have hEq1 : (f₁.app ⟨op T'⟩).toFunctor.map hisoP.hom ≫
          (objIso T' (rAbs.obj ((inclFibre (F := Q) T g).obj q))).hom ≫
          (f₂.naturality u.op.toLoc).hom.toNatTrans.app ((inclFibre (F := Q) T g).obj q) =
        (f₁.app ⟨op T'⟩).toFunctor.map hisoP.hom ≫
          (f₁.naturality u.op.toLoc).hom.toNatTrans.app ((inclFibre (F := Q) T g).obj q) ≫
          (Z.map u.op.toLoc).toFunctor.map (objIso T ((inclFibre (F := Q) T g).obj q)).hom := by
        rw [← Category.assoc ((f₁.app ⟨op T'⟩).toFunctor.map hisoP.hom), hnatP, Category.assoc]
        rw [hObj1, hObj2]
        dsimp only [ηApp, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
        simp only [Category.assoc, Functor.map_comp]
        have hcancelL :
            (f₂.app ⟨op T'⟩).toFunctor.map eqT' ≫
            (f₂.app ⟨op T'⟩).toFunctor.map hisoP.hom ≫
            (f₂.naturality u.op.toLoc).hom.toNatTrans.app ((inclFibre (F := Q) T g).obj q) =
            (f₂.app ⟨op T'⟩).toFunctor.map (eqT' ≫ hisoP.hom ≫ rAbs.map eqTinv) ≫
            (f₂.naturality u.op.toLoc).hom.toNatTrans.app ((i.app ⟨op (Over.mk g)⟩).toFunctor.obj q) ≫
            (Z.map u.op.toLoc).toFunctor.map ((f₂.app ⟨op T⟩).toFunctor.map eqT) := by
          simp only [Functor.map_comp, Category.assoc]
          congr 2
          calc (f₂.naturality u.op.toLoc).hom.toNatTrans.app ((inclFibre (F := Q) T g).obj q)
              = (f₂.app ⟨op T'⟩).toFunctor.map (rAbs.map (eqTinv ≫ eqT)) ≫
                (f₂.naturality u.op.toLoc).hom.toNatTrans.app ((inclFibre (F := Q) T g).obj q) := by
                  simp [eqTinv, eqT]
            _ = (f₂.app ⟨op T'⟩).toFunctor.map (rAbs.map eqTinv) ≫
                ((f₂.app ⟨op T'⟩).toFunctor.map (rAbs.map eqT) ≫
                (f₂.naturality u.op.toLoc).hom.toNatTrans.app ((inclFibre (F := Q) T g).obj q)) := by
                  simp only [Functor.map_comp, Category.assoc]
            _ = _ := by rw [hnat2]
        erw [hcancelL]
        have hmod'' := congrArg (· ≫ (Z.map u.op.toLoc).toFunctor.map ((f₂.app ⟨op T⟩).toFunctor.map eqT)) hmod'
        simp only [Category.assoc] at hmod''
        have hmod3 :
            (f₁.app ⟨op T'⟩).toFunctor.map eqT'inv ≫
              (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η ⟨op (Over.mk (u ≫ g))⟩)).hom.app
                ((Q.map f_over.op.toLoc).toFunctor.obj q) ≫
              (f₂.app ⟨op T'⟩).toFunctor.map (eqT' ≫ hisoP.hom ≫ rAbs.map eqTinv) ≫
              (f₂.naturality u.op.toLoc).hom.toNatTrans.app ((i.app ⟨op (Over.mk g)⟩).toFunctor.obj q) ≫
              (Z.map u.op.toLoc).toFunctor.map ((f₂.app ⟨op T⟩).toFunctor.map eqT) =
            (f₁.app ⟨op T'⟩).toFunctor.map eqT'inv ≫
              (f₁.app ⟨op T'⟩).toFunctor.map (eqT' ≫ hisoP.hom ≫ rAbs.map eqTinv) ≫
              (f₁.naturality u.op.toLoc).hom.toNatTrans.app ((i.app ⟨op (Over.mk g)⟩).toFunctor.obj q) ≫
              (Z.map u.op.toLoc).toFunctor.map
                ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η ⟨op (Over.mk g)⟩)).hom.app q) ≫
              (Z.map u.op.toLoc).toFunctor.map ((f₂.app ⟨op T⟩).toFunctor.map eqT) := by
          dsimp only [eqT', hisoP, rAbs, eqTinv]
          exact congrArg ((f₁.app ⟨op T'⟩).toFunctor.map eqT'inv ≫ ·) hmod''
        refine hmod3.trans ?_
        simp only [Functor.map_comp, Category.assoc]
        rw [← Category.assoc ((f₁.app ⟨op T'⟩).toFunctor.map eqT'inv),
          ← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
          CategoryTheory.Functor.map_id, Category.id_comp]
        congr 1
        calc (f₁.app ⟨op T'⟩).toFunctor.map (rAbs.map eqTinv) ≫
            (f₁.naturality u.op.toLoc).hom.toNatTrans.app ((i.app ⟨op (Over.mk g)⟩).toFunctor.obj q) ≫
            (Z.map u.op.toLoc).toFunctor.map
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η ⟨op (Over.mk g)⟩)).hom.app q) ≫
            (Z.map u.op.toLoc).toFunctor.map ((f₂.app ⟨op T⟩).toFunctor.map eqT)
            = (f₁.app ⟨op T'⟩).toFunctor.map (rAbs.map eqTinv) ≫
              (f₁.app ⟨op T'⟩).toFunctor.map (rAbs.map eqT) ≫
              (f₁.naturality u.op.toLoc).hom.toNatTrans.app ((inclFibre (F := Q) T g).obj q) ≫
              (Z.map u.op.toLoc).toFunctor.map ((f₁.app ⟨op T⟩).toFunctor.map eqTinv) ≫
              (Z.map u.op.toLoc).toFunctor.map
                ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η ⟨op (Over.mk g)⟩)).hom.app q) ≫
              (Z.map u.op.toLoc).toFunctor.map ((f₂.app ⟨op T⟩).toFunctor.map eqT) := by
                rw [← Category.assoc ((f₁.app ⟨op T'⟩).toFunctor.map (rAbs.map eqT)),
                  hnat1, Category.assoc]
                congr 2
                have hcancel : (Z.map u.op.toLoc).toFunctor.map ((f₁.app ⟨op T⟩).toFunctor.map eqT) ≫
                    (Z.map u.op.toLoc).toFunctor.map ((f₁.app ⟨op T⟩).toFunctor.map eqTinv) = 𝟙 _ := by
                  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
                    eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id,
                    CategoryTheory.Functor.map_id]
                rw [← Category.assoc ((Z.map u.op.toLoc).toFunctor.map ((f₁.app ⟨op T⟩).toFunctor.map eqT)),
                  hcancel, Category.id_comp]
          _ = _ := by
                rw [← Category.assoc ((f₁.app ⟨op T'⟩).toFunctor.map _),
                  ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
                  eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id,
                  CategoryTheory.Functor.map_id, Category.id_comp]
                rfl
      exact (cancel_epi ((f₁.app ⟨op T'⟩).toFunctor.map hisoP.hom)).mp hEq1)

end HodgeAtoms.Stack
