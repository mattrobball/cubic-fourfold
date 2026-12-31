module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.first_arrows
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.first_comparison

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (ι map)
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A graded point computing the first chart coordinate computes the second
whenever both projections are induced from the common embedding chart. -/
theorem regularSpecialization_firstTransfer {S : Scheme.{0}} {W Y : StackOver S}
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
    ∀ {X Z : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X Z}
      (t : StackInGroupoids.Hom Z Y.X) (W₁ W₂ C : RelativeConeEmbeddingChart p)
      (α : NormalSheafChartChange p coneSchemeMapComp C W₁)
      (β : NormalSheafChartChange p coneSchemeMapComp C W₂)
      {x : X.toSchPseudofunctor.CoGrothendieck} [IsAffine x.base] (r : x ⟶ C.point)
      (R : (map t).obj (schemePointObject W₁.toTarget) ⟶ schemePointObject a)
      (T : (map t).obj (schemePointObject W₂.toTarget) ⟶ schemePointObject b)
      {y : D.total.X.toSchPseudofunctor.CoGrothendieck}
      (θ : P.obj y ⟶ (map t).obj ((map p).obj x)) [IsIso θ.base]
      {H : Scheme.{0}} [IsAffine H] (h : H ⟶ C.P) (l : x.base ⟶ H),
    l ≫ h = r.base ≫ C.i →
    let pt := fun (D : RelativeConeEmbeddingChart p)
      (q : NormalSheafChartChange p coneSchemeMapComp C D) =>
      (show C.point ⟶ D.point from
        (ι X.toSchPseudofunctor C.U).map ((q.sourceCell.hom.as.app ⟨op C.U⟩).toNatTrans.app ⟨⟨𝟙 C.U⟩⟩) ≫
          (map D.toSource).map (schemeStackHomT C.U (𝟙 C.U ≫ q.ambient.chartMap)))
    let edge := fun D : RelativeConeEmbeddingChart p =>
      (show (map p).obj D.point ⟶ schemePointObject D.toTarget from
        (ι Z.toSchPseudofunctor D.U).map ((D.overTarget.inv.as.app ⟨op D.U⟩).toNatTrans.app ⟨⟨𝟙 D.U⟩⟩) ≫
          (map D.toTarget).map (schemeStackHomT D.U (𝟙 D.U ≫ D.i)))
    ∀ (e₁ : y ⟶ schemePointObject aD) (e₂ : y ⟶ schemePointObject bD),
    P.map e₁ ≫ ta = θ ≫ (map t).map ((map p).map (r ≫ pt W₁ α) ≫ edge W₁) ≫ R →
    P.map e₂ ≫ tb = θ ≫ (map t).map ((map p).map (r ≫ pt W₂ β) ≫ edge W₂) ≫ T →
    let I := K.ideal ⟨⊤, isAffineOpen_top A⟩
    let J := L.ideal ⟨⊤, isAffineOpen_top B⟩
    let EA := Scheme.AffineZariskiSite.relativeGluingData
      (Scheme.IdealSheafData.extReesStructureMap_coequifibered K)
    let EB := Scheme.AffineZariskiSite.relativeGluingData
      (Scheme.IdealSheafData.extReesStructureMap_coequifibered L)
    let cA : Spec (.of (extendedReesAlgebra I)) ⟶ U.left := EA.cover.f ⟨⊤, isAffineOpen_top A⟩
    let cB : Spec (.of (extendedReesAlgebra J)) ⟶ V.left := EB.cover.f ⟨⊤, isAffineOpen_top B⟩
    let σI := Spec.map (CommRingCat.ofHom (extendedReesAlgebra.symbol I).toRingHom)
    let σJ := Spec.map (CommRingCat.ofHom (extendedReesAlgebra.symbol J).toRingHom)
    let f : H ⟶ A := h ≫ α.ambient.ambientMap ≫ R.base
    let g : H ⟶ B := h ≫ β.ambient.ambientMap ≫ T.base
    ∀ (M : Ideal Γ(H, ⊤)) (hf : I ≤ M.comap f.appTop.hom) (hg : J ≤ M.comap g.appTop.hom)
      {F : Type} [Field F] (ν : Γ(x.base, ⊤) ≃+* F)
      (a₁ : I.AssociatedGraded →+* F) (a₂ : J.AssociatedGraded →+* F),
    let δ := θ.base ≫ x.base.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ν.symm.toRingHom)
    e₁.base = δ ≫ Spec.map (CommRingCat.ofHom (R := I.AssociatedGraded) (S := F) a₁) ≫ σI ≫ cA →
    e₂.base = δ ≫ Spec.map (CommRingCat.ofHom (R := J.AssociatedGraded) (S := F) a₂) ≫ σJ ≫ cB →
    ∀ w : M.AssociatedGraded →+* F,
      w.comp (algebraMap Γ(H, ⊤) _) = ν.toRingHom.comp l.appTop.hom →
      w.comp (Ideal.AssociatedGraded.map f.appTop.hom hf) = a₁ →
      w.comp (Ideal.AssociatedGraded.map g.appTop.hom hg) = a₂ := by
  intro U V aD bD pa pb P ta tb ha hb ht X Z p t W₁ W₂ C α β x _ r R T y θ _ H _ h l hl
    pt edge e₁ e₂ eq₁ eq₂ I J EA EB cA cB σI σJ f g M hf hg F _ ν a₁ a₂ δ he₁ he₂ w hw hw₁
  obtain ⟨u,v,d,hu,hv,hd,eu,ev⟩ := regularSpecialization_firstArrows t W₁ W₂ C α β r R T θ h l hl
  let j := (map t).obj
    ⟨H, (Z.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj (schemePointObject C.toTarget).fiber⟩
  have : IsAffine j.base := inferInstanceAs (IsAffine H)
  have cmp := regularSpecialization_firstComparison D a₀ b₀ K L a b aD bD pa pb ta tb ha hb ht
    (h := j) u v d e₁ e₂ (eq₁.trans eu.symm) (eq₂.trans ev.symm)
  dsimp only at cmp
  rw [hu,hv,hd] at cmp
  let z := Spec.map (CommRingCat.ofHom (R := M.AssociatedGraded) (S := F) w)
  have hz : (δ ≫ z) ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(H, ⊤) M.AssociatedGraded)) ≫
      H.isoSpec.inv = θ.base ≫ l := by
    have eq : CommRingCat.ofHom (algebraMap Γ(H, ⊤) M.AssociatedGraded) ≫
        CommRingCat.ofHom (R := M.AssociatedGraded) (S := F) w ≫ CommRingCat.ofHom ν.symm.toRingHom = l.appTop := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro s
      change ν.symm ((w.comp (algebraMap Γ(H, ⊤) _)) s) = l.appTop s
      rw [hw]
      exact ν.symm_apply_apply _
    unfold δ z
    rw [Category.assoc, Category.assoc, Category.assoc,
      ← Category.assoc (Spec.map _) (Spec.map _), ← Spec.map_comp,
      ← Category.assoc (Spec.map _) (Spec.map _), ← Spec.map_comp, eq,
      ← Category.assoc x.base.isoSpec.hom, Scheme.isoSpec_hom_naturality, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have h₁ : z ≫ Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map f.appTop.hom hf)) =
      Spec.map (CommRingCat.ofHom (R := I.AssociatedGraded) (S := F) a₁) := by
    unfold z
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext hw₁)
  have h₂ := cmp M hf hg (δ ≫ z) hz (by
    rw [Category.assoc, ← Category.assoc z, h₁]
    exact he₁)
  have hc : IsIso cB := (regularSpecialization_reesTop L b₀).1
  have hs : AlgebraicGeometry.IsClosedImmersion σJ :=
    AlgebraicGeometry.IsClosedImmersion.spec_of_surjective _ (extendedReesAlgebra.symbol_surjective J)
  have hn : IsIso (CommRingCat.ofHom ν.symm.toRingHom) :=
    ⟨CommRingCat.ofHom ν.toRingHom, CommRingCat.hom_ext (RingHom.ext ν.apply_symm_apply),
      CommRingCat.hom_ext (RingHom.ext ν.symm_apply_apply)⟩
  have hδ : IsIso δ := by unfold δ; infer_instance
  have e : δ ≫ Spec.map (CommRingCat.ofHom (R := J.AssociatedGraded) (S := F) a₂) ≫ σJ ≫ cB =
      (δ ≫ z) ≫ Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map g.appTop.hom hg)) ≫
        σJ ≫ cB := he₂.symm.trans h₂
  rw [Category.assoc δ z, cancel_epi δ, ← Category.assoc z, cancel_mono,
    ← Spec.map_comp] at e
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective e.symm)
end HodgeAtoms.Stack
