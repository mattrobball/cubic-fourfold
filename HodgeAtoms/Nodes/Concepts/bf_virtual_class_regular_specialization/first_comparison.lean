module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.first_rees
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.first_lift
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.chart_data

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A graded point which computes the first lift of a deformation point also
computes the second lift, provided their projections agree through the
comparison object and the second chart has the terminal lifting property. -/
theorem regularSpecialization_firstComparison {S : Scheme.{0}} {W Y : StackOver S}
    {i : StackOver.Hom W Y} (D : StackDeformationSpace i)
    {A B : Scheme.{0}} [IsAffine A] [IsAffine B] (a₀ : A ⟶ S) (b₀ : B ⟶ S)
    (K : A.IdealSheafData) (L : B.IdealSheafData)
    (a : StackInGroupoids.Hom (schemeStack A) Y.X)
    (b : StackInGroupoids.Hom (schemeStack B) Y.X) :
    let U := Scheme.IdealSheafData.deformationSpace K
    let V := Scheme.IdealSheafData.deformationSpace L
    ∀ (aD : StackInGroupoids.Hom (schemeStack U.left) D.total.X)
      (bD : StackInGroupoids.Hom (schemeStack V.left) D.total.X),
    aD.vcomp D.parameter = schemeStackMap (U.hom ≫ AffineSpace.map PUnit.{1} a₀) →
    bD.vcomp D.parameter = schemeStackMap (V.hom ≫ AffineSpace.map PUnit.{1} b₀) →
    let P := map D.projection.left
    ∀ (ta : P.obj (schemePointObject aD) ⟶ schemePointObject a)
      (tb : P.obj (schemePointObject bD) ⟶ schemePointObject b),
    ta.base = U.hom ≫ (𝔸(PUnit.{1}; A) ↘ A) →
    tb.base = V.hom ≫ (𝔸(PUnit.{1}; B) ↘ B) →
    Nonempty (IsTerminal (CostructuredArrow.mk tb)) →
    ∀ {h : Y.X.toSchPseudofunctor.CoGrothendieck} [IsAffine h.base]
      (F : h ⟶ schemePointObject a) (G : h ⟶ schemePointObject b)
      {x : D.total.X.toSchPseudofunctor.CoGrothendieck}
      (r : P.obj x ⟶ h) (d : x ⟶ schemePointObject aD) (e : x ⟶ schemePointObject bD),
    P.map d ≫ ta = r ≫ F → P.map e ≫ tb = r ≫ G →
    let I := K.ideal ⟨⊤, isAffineOpen_top A⟩
    let J := L.ideal ⟨⊤, isAffineOpen_top B⟩
    let EA := Scheme.AffineZariskiSite.relativeGluingData
      (Scheme.IdealSheafData.extReesStructureMap_coequifibered K)
    let EB := Scheme.AffineZariskiSite.relativeGluingData
      (Scheme.IdealSheafData.extReesStructureMap_coequifibered L)
    let cA : Spec (.of (extendedReesAlgebra I)) ⟶ U.left := EA.cover.f ⟨⊤, isAffineOpen_top A⟩
    let cB : Spec (.of (extendedReesAlgebra J)) ⟶ V.left := EB.cover.f ⟨⊤, isAffineOpen_top B⟩
    let f : h.base ⟶ A := F.base
    let g : h.base ⟶ B := G.base
    ∀ (M : Ideal Γ(h.base, ⊤)) (hf : I ≤ M.comap f.appTop.hom)
      (hg : J ≤ M.comap g.appTop.hom) (w : x.base ⟶ Spec (.of M.AssociatedGraded)),
    let σI := Spec.map (CommRingCat.ofHom (extendedReesAlgebra.symbol I).toRingHom)
    let σJ := Spec.map (CommRingCat.ofHom (extendedReesAlgebra.symbol J).toRingHom)
    let u : Spec (.of M.AssociatedGraded) ⟶ Spec (.of I.AssociatedGraded) :=
      Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map f.appTop.hom hf))
    let v : Spec (.of M.AssociatedGraded) ⟶ Spec (.of J.AssociatedGraded) :=
      Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map g.appTop.hom hg))
    w ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(h.base, ⊤) M.AssociatedGraded)) ≫
      h.base.isoSpec.inv = r.base →
    d.base = w ≫ u ≫ σI ≫ cA → e.base = w ≫ v ≫ σJ ≫ cB := by
  intro U V aD bD pa pb P ta tb ha hb ht h _ F G x r d e hd he
    I J EA EB cA cB f g M hf hg w σI σJ u v hw wd
  obtain ⟨l, hl, pl, sl, -⟩ := regularSpecialization_firstRees K a₀ f M hf
  obtain ⟨k, -, -, sk, uniq⟩ := regularSpecialization_firstRees L b₀ g M hg
  obtain ⟨par, hp, heval, -⟩ := exists_parameter_points D.parameter
  let q := Spec.map (CommRingCat.ofHom (algebraMap Γ(h.base, ⊤) (extendedReesAlgebra M))) ≫
    h.base.isoSpec.inv
  let σ : Spec (.of M.AssociatedGraded) ⟶ Spec (.of (extendedReesAlgebra M)) := Spec.map (CommRingCat.ofHom (extendedReesAlgebra.symbol M).toRingHom)
  have hq : (w ≫ σ) ≫ q = r.base := by
    unfold q σ
    rw [Category.assoc, ← Category.assoc (Spec.map _) (Spec.map _), ← Spec.map_comp]
    refine Eq.trans ?_ hw
    exact congrArg (fun z => w ≫ Spec.map z ≫ h.base.isoSpec.inv)
      (CommRingCat.hom_ext (RingHom.ext (extendedReesAlgebra.symbol M).commutes))
  obtain ⟨m, hm, pm, wm⟩ := regularSpecialization_firstLift D.projection.left ta tb ht
    F G r d e hd he q l (by rw [ha]; exact hl) (w ≫ σ) hq
    (by rw [Category.assoc, sl]; exact wd.symm) par hp
  rw [hb] at hm
  rw [heval bD _ pb, heval aD _ pa] at pm
  have mk : m = k := uniq m hm (by rw [pm]; exact pl)
  rw [← wm, mk, Category.assoc, sk]
end HodgeAtoms.Stack
