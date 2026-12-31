module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.cover.cell
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.cover.induced.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

/-- The diagram chase behind the comparison of classifying maps. -/
private theorem classifying_chase {A : Type 1} [Category.{0} A] [IsGroupoid A]
    {α₁ α₂ α₃ n₂ n₃ n₄ n₅ m₁ m₂ q₁ q₂ γ₄ γ₅ γ₆ : A}
    (aT : α₁ ⟶ α₂) (aS : α₂ ⟶ α₃) (na₂ : n₂ ⟶ α₂) (na₃ : n₃ ⟶ α₃) (P : n₂ ⟶ n₃) (Pi : n₃ ⟶ n₂)
    (K : n₃ ⟶ n₄) (E : n₂ ⟶ m₁) (M : m₁ ⟶ m₂) (F : m₂ ⟶ n₅) (Ri : n₅ ⟶ n₄) (Rn : n₄ ⟶ n₅)
    (nc₄ : n₄ ⟶ γ₄) (nc₅ : n₅ ⟶ γ₅) (gS : γ₅ ⟶ γ₄) (t₁ : m₁ ⟶ q₁) (t₂ : m₂ ⟶ q₂)
    (Q : q₁ ⟶ q₂) (mac : q₁ ⟶ α₁) (mc : q₂ ⟶ γ₆) (gT : γ₆ ⟶ γ₅)
    (hS : P ≫ na₃ = na₂ ≫ aS) (hP : P ≫ Pi = 𝟙 _) (hRn : Rn ≫ Ri = 𝟙 _)
    (hL : Pi ≫ E ≫ M ≫ F = K ≫ Rn) (hR : Ri ≫ nc₄ = nc₅ ≫ gS)
    (aTi : α₂ ⟶ α₁) (Fi : n₅ ⟶ m₂) (gTi : γ₅ ⟶ γ₆) (haT : aT ≫ aTi = 𝟙 _)
    (hF : F ≫ Fi = 𝟙 _) (hgT : gTi ≫ gT = 𝟙 _)
    (ha : E ≫ t₁ ≫ mac = na₂ ≫ aTi) (hc : Fi ≫ t₂ ≫ mc = nc₅ ≫ gTi)
    (ht : M ≫ t₂ = t₁ ≫ Q) :
    (aT ≫ aS) ≫ inv na₃ ≫ K ≫ nc₄ = (inv mac ≫ Q ≫ mc) ≫ gT ≫ gS := by
  have h₁ : aS ≫ inv na₃ = inv na₂ ≫ P := by
    rw [IsIso.comp_inv_eq, Category.assoc, hS, IsIso.inv_hom_id_assoc]
  have hK : P ≫ K = E ≫ M ≫ F ≫ Ri := by
    have h := congrArg (fun k => P ≫ k ≫ Ri) hL
    simp only [Category.assoc] at h
    rw [hRn, Category.comp_id, reassoc_of% hP] at h
    exact h.symm
  have h₂ : aT ≫ inv na₂ ≫ E = inv mac ≫ inv t₁ := by
    apply (cancel_mono (t₁ ≫ mac)).1
    rw [Category.assoc, Category.assoc, Category.assoc, ha, IsIso.inv_hom_id_assoc,
      haT, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id]
  have h₃ : F ≫ nc₅ = t₂ ≫ mc ≫ gT := by
    have h := congrArg (fun k => F ≫ k ≫ gT) hc
    simp only [Category.assoc] at h
    rw [reassoc_of% hF, hgT, Category.comp_id] at h
    exact h.symm
  simp only [Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% hK, hR, reassoc_of% h₂, reassoc_of% h₃, reassoc_of% ht, IsIso.inv_hom_id_assoc]

/-- Naturality of a two-cell, at an arrow. -/
private theorem cellAt_natural {X Y : SchPseudofunctor.{0}} {a b : X ⟶ Y} (e : a ≅ b)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) {x y : X.obj V} (m : x ⟶ y) :
    (a.app V).toFunctor.map m ≫ cellAt e.hom V y =
      cellAt e.hom V x ≫ (b.app V).toFunctor.map m :=
  (e.hom.as.app V).toNatTrans.naturality m

private theorem cellAt_hom_inv {X Y : SchPseudofunctor.{0}} {a b : X ⟶ Y} (e : a ≅ b)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : X.obj V) :
    cellAt e.hom V x ≫ cellAt e.inv V x = 𝟙 _ :=
  congrArg (fun m => (m.as.app V).toNatTrans.app x) e.hom_inv_id

private theorem cellAt_inv_hom {X Y : SchPseudofunctor.{0}} {a b : X ⟶ Y} (e : a ≅ b)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : X.obj V) :
    cellAt e.inv V x ≫ cellAt e.hom V x = 𝟙 _ :=
  congrArg (fun m => (m.as.app V).toNatTrans.app x) e.inv_hom_id

private theorem cellAt_inv {X Y : SchPseudofunctor.{0}} {a b : X ⟶ Y} (e : a ≅ b)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : X.obj V) [IsIso (cellAt e.hom V x)] :
    cellAt e.inv V x = inv (cellAt e.hom V x) := by
  apply IsIso.eq_inv_of_hom_inv_id
  exact cellAt_hom_inv e V x

/-- The comparison of classifying maps, over arbitrary stacks: the cells of a
map of two fibre product diagrams, read at a point. -/
private theorem classifying_general {Wc Wb Pa Pc Ba Bc Q Bs T Sa Sc : SchPseudofunctor.{0}}
    (fa : Wc ⟶ Pa) (ga : Wc ⟶ Pc) (L : Wc ⟶ Wb) (cfL : Wb ⟶ Ba) (csL : Wb ⟶ Bc)
    (A : Pa ⟶ Ba) (C : Pc ⟶ Bc) (p : Pa ⟶ Q) (r : Pc ⟶ Q) (m : Q ⟶ Bs) (n : Bs ⟶ T)
    (q : Q ⟶ T) (pb : Ba ⟶ Bs) (rb : Bc ⟶ Bs) (sq : Pa ⟶ Sa) (sa : Ba ⟶ Sa) (al : Sa ⟶ T)
    (sqc : Pc ⟶ Sc) (sc : Bc ⟶ Sc) (gm : Sc ⟶ T)
    (θf : m ≫ n ≅ q) (ma : p ≫ q ≅ sq ≫ al) (mc : r ≫ q ≅ sqc ≫ gm)
    (na : pb ≫ n ≅ sa ≫ al) (nc : rb ≫ n ≅ sc ≫ gm)
    (Ea : p ≫ m ≅ A ≫ pb) (Ec : r ≫ m ≅ C ≫ rb) (Ta : sq ≅ A ≫ sa) (Tc : sqc ≅ C ≫ sc)
    (comm : fa ≫ p ≅ ga ≫ r) (commb : cfL ≫ pb ≅ csL ≫ rb)
    (fc : fa ≫ A ≅ L ≫ cfL) (sd : ga ≫ C ≅ L ≫ csL)
    (y₁ : fa ≫ sq ≅ L ≫ cfL ≫ sa) (y₂ : ga ≫ sqc ≅ L ≫ csL ≫ sc)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : Wc.obj V)
    [IsGroupoid (T.obj V)] [IsGroupoid (Bs.obj V)] [IsGroupoid (Sa.obj V)]
    [IsGroupoid (Sc.obj V)]
    (L₁ : (n.app V).toFunctor.map (cellAt Ea.inv V ((fa.app V).toFunctor.obj x)) ≫
        cellAt θf.hom V ((p.app V).toFunctor.obj ((fa.app V).toFunctor.obj x)) ≫
        cellAt ma.hom V ((fa.app V).toFunctor.obj x) =
      cellAt na.hom V ((A.app V).toFunctor.obj ((fa.app V).toFunctor.obj x)) ≫
        (al.app V).toFunctor.map (cellAt Ta.inv V ((fa.app V).toFunctor.obj x)))
    (L₃ : (n.app V).toFunctor.map (cellAt Ec.inv V ((ga.app V).toFunctor.obj x)) ≫
        cellAt θf.hom V ((r.app V).toFunctor.obj ((ga.app V).toFunctor.obj x)) ≫
        cellAt mc.hom V ((ga.app V).toFunctor.obj x) =
      cellAt nc.hom V ((C.app V).toFunctor.obj ((ga.app V).toFunctor.obj x)) ≫
        (gm.app V).toFunctor.map (cellAt Tc.inv V ((ga.app V).toFunctor.obj x)))
    (L₂ : (pb.app V).toFunctor.map (cellAt fc.inv V x) ≫
        cellAt Ea.inv V ((fa.app V).toFunctor.obj x) ≫
        (m.app V).toFunctor.map (cellAt comm.hom V x) ≫
        cellAt Ec.hom V ((ga.app V).toFunctor.obj x) =
      cellAt commb.hom V ((L.app V).toFunctor.obj x) ≫
        (rb.app V).toFunctor.map (cellAt sd.inv V x))
    (h₁ : cellAt y₁.hom V x = cellAt Ta.hom V ((fa.app V).toFunctor.obj x) ≫
        (sa.app V).toFunctor.map (cellAt fc.hom V x))
    (h₂ : cellAt y₂.hom V x = cellAt Tc.hom V ((ga.app V).toFunctor.obj x) ≫
        (sc.app V).toFunctor.map (cellAt sd.hom V x)) :
    (al.app V).toFunctor.map (cellAt y₁.hom V x) ≫
        cellAt na.inv V ((cfL.app V).toFunctor.obj ((L.app V).toFunctor.obj x)) ≫
        (n.app V).toFunctor.map (cellAt commb.hom V ((L.app V).toFunctor.obj x)) ≫
        cellAt nc.hom V ((csL.app V).toFunctor.obj ((L.app V).toFunctor.obj x)) =
      (cellAt ma.inv V ((fa.app V).toFunctor.obj x) ≫
          (q.app V).toFunctor.map (cellAt comm.hom V x) ≫
          cellAt mc.hom V ((ga.app V).toFunctor.obj x)) ≫
        (gm.app V).toFunctor.map (cellAt y₂.hom V x) := by
  let z := (fa.app V).toFunctor.obj x
  let z' := (ga.app V).toFunctor.obj x
  let w := (L.app V).toFunctor.obj x
  let cf := (cfL.app V).toFunctor.obj w
  let cs := (csL.app V).toFunctor.obj w
  let Az := (A.app V).toFunctor.obj z
  let Cz := (C.app V).toFunctor.obj z'
  let n' := (n.app V).toFunctor
  let pb' := (pb.app V).toFunctor
  let rb' := (rb.app V).toFunctor
  let al' := (al.app V).toFunctor
  let gm' := (gm.app V).toFunctor
  let sa' := (sa.app V).toFunctor
  let sc' := (sc.app V).toFunctor
  let e₁ : Az ⟶ cf := cellAt fc.hom V x
  let e₂ : cf ⟶ Az := cellAt fc.inv V x
  let f₁ : Cz ⟶ cs := cellAt sd.hom V x
  let f₂ : cs ⟶ Cz := cellAt sd.inv V x
  have e12 : e₁ ≫ e₂ = 𝟙 _ := cellAt_hom_inv fc V x
  have f21 : f₂ ≫ f₁ = 𝟙 _ := cellAt_inv_hom sd V x
  have hP : n'.map (pb'.map e₁) ≫ n'.map (pb'.map e₂) = 𝟙 _ := by
    rw [← n'.map_comp, ← pb'.map_comp, e12, pb'.map_id, n'.map_id]
  have hRn : n'.map (rb'.map f₂) ≫ n'.map (rb'.map f₁) = 𝟙 _ := by
    rw [← n'.map_comp, ← rb'.map_comp, f21, rb'.map_id, n'.map_id]
  have hS : n'.map (pb'.map e₁) ≫ cellAt na.hom V cf = cellAt na.hom V Az ≫ al'.map (sa'.map e₁) :=
    cellAt_natural na V e₁
  have hR : n'.map (rb'.map f₁) ≫ cellAt nc.hom V cs = cellAt nc.hom V Cz ≫ gm'.map (sc'.map f₁) :=
    cellAt_natural nc V f₁
  have L₂' := congrArg (fun k => n'.map k) L₂
  erw [n'.map_comp, n'.map_comp, n'.map_comp, n'.map_comp] at L₂'
  have haT : al'.map (cellAt Ta.hom V z) ≫ al'.map (cellAt Ta.inv V z) = 𝟙 _ := by
    erw [← al'.map_comp]
    exact (congrArg (fun k => al'.map k) (cellAt_hom_inv Ta V z)).trans (al'.map_id _)
  have hF : n'.map (cellAt Ec.hom V z') ≫ n'.map (cellAt Ec.inv V z') = 𝟙 _ := by
    erw [← n'.map_comp]
    exact (congrArg (fun k => n'.map k) (cellAt_hom_inv Ec V z')).trans (n'.map_id _)
  have hgT : gm'.map (cellAt Tc.inv V z') ≫ gm'.map (cellAt Tc.hom V z') = 𝟙 _ := by
    erw [← gm'.map_comp]
    exact (congrArg (fun k => gm'.map k) (cellAt_inv_hom Tc V z')).trans (gm'.map_id _)
  have ht : n'.map ((m.app V).toFunctor.map (cellAt comm.hom V x)) ≫
        cellAt θf.hom V ((r.app V).toFunctor.obj z') =
      cellAt θf.hom V ((p.app V).toFunctor.obj z) ≫
        (q.app V).toFunctor.map (cellAt comm.hom V x) :=
    cellAt_natural θf V (cellAt comm.hom V x)
  have key := classifying_chase
    (al'.map (cellAt Ta.hom V z)) (al'.map (sa'.map e₁))
    (cellAt na.hom V Az) (cellAt na.hom V cf)
    (n'.map (pb'.map e₁)) (n'.map (pb'.map e₂)) _ (n'.map (cellAt Ea.inv V z)) _
    (n'.map (cellAt Ec.hom V z')) (n'.map (rb'.map f₁)) (n'.map (rb'.map f₂))
    (cellAt nc.hom V cs) (cellAt nc.hom V Cz) (gm'.map (sc'.map f₁))
    (cellAt θf.hom V ((p.app V).toFunctor.obj z)) (cellAt θf.hom V ((r.app V).toFunctor.obj z')) _
    (cellAt ma.hom V z) (cellAt mc.hom V z') (gm'.map (cellAt Tc.hom V z'))
    hS hP hRn L₂' hR (al'.map (cellAt Ta.inv V z)) (n'.map (cellAt Ec.inv V z'))
    (gm'.map (cellAt Tc.inv V z')) haT hF hgT L₁ L₃ ht
  have m₁ : al'.map (cellAt y₁.hom V x) = al'.map (cellAt Ta.hom V z) ≫ al'.map (sa'.map e₁) :=
    (congrArg (fun k => al'.map k) h₁).trans (al'.map_comp _ _)
  have m₂ : gm'.map (cellAt y₂.hom V x) = gm'.map (cellAt Tc.hom V z') ≫ gm'.map (sc'.map f₁) :=
    (congrArg (fun k => gm'.map k) h₂).trans (gm'.map_comp _ _)
  have i₁ : cellAt na.inv V cf = inv (cellAt na.hom V cf) := cellAt_inv na V cf
  have i₂ : cellAt ma.inv V z = inv (cellAt ma.hom V z) := cellAt_inv ma V z
  erw [m₁, m₂, i₁, i₂]
  exact key

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

/-- The induced map of common spaces carries the comparison of classifying maps
to the comparison of classifying maps, up to the scheme-valued comparisons of
the projections to the two pair quotients. -/
theorem inducedDiagram_commonClassifyingCell {K : Type} [Field K] {t : ℕ}
    {Q : StackOver (Spec (CommRingCat.of K))}
    {q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme K (ULift.{0} (Fin t))))
      (Over.mk (𝟙 (Spec (CommRingCat.of K)))))}
    (D : EdidinGrahamRelativeMixedSpaces q) {v d : ℤ}
    (a c : EdidinGrahamStablePair (K := K) t v d) :
    let f : St (a.common c q).X ⟶ St (a.common c D.baseAction).X :=
      ((D.inducedDiagram v d).common a c).left
    ∀ (y₁ : ((a.commonFst c q).left ≫ (StackOver.twoFibreProductSnd q a.classifying).left :
          St (a.common c q).X ⟶ St (schemeStack a.pair.quotient.left)) ≅
        f ≫ (a.commonFst c D.baseAction).left ≫
          (StackOver.twoFibreProductSnd D.baseAction a.classifying).left)
      (y₂ : ((a.commonSnd c q).left ≫ (StackOver.twoFibreProductSnd q c.classifying).left :
          St (a.common c q).X ⟶ St (schemeStack c.pair.quotient.left)) ≅
        f ≫ (a.commonSnd c D.baseAction).left ≫
          (StackOver.twoFibreProductSnd D.baseAction c.classifying).left)
      (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : (a.common c q).X.toSchPseudofunctor.obj V),
      (a.classifying.left.app V).toFunctor.map (cellAt y₁.hom V x) ≫
          cellAt (commonClassifyingCell D.baseAction a c).hom V ((f.app V).toFunctor.obj x) =
        cellAt (commonClassifyingCell q a c).hom V x ≫
          (c.classifying.left.app V).toFunctor.map (cellAt y₂.hom V x) := by
  intro f y₁ y₂ V x
  let δ := D.inducedDiagram v d
  have thin {B : Scheme.{0}} {m n : (schemeStack B).toSchPseudofunctor.obj V} (g h : m ⟶ n) :
      g = h := Discrete.hom_eq (X := m.down) (Y := n.down)
  have gT : IsGroupoid ((quotientStackOver (Grp.X (TauCeti.SplitTorus.groupScheme K
      (ULift.{0} (Fin t)))) (Over.mk (𝟙 (Spec (CommRingCat.of K))))).X.toSchPseudofunctor.obj V) :=
    (quotientStackOver (Grp.X (TauCeti.SplitTorus.groupScheme K (ULift.{0} (Fin t))))
      (Over.mk (𝟙 (Spec (CommRingCat.of K))))).X.isGroupoid V.as.unop
  have gsa : IsGroupoid ((schemeStack a.pair.quotient.left).toSchPseudofunctor.obj V) :=
    (schemeStack a.pair.quotient.left).isGroupoid V.as.unop
  have gsc : IsGroupoid ((schemeStack c.pair.quotient.left).toSchPseudofunctor.obj V) :=
    (schemeStack c.pair.quotient.left).isGroupoid V.as.unop
  have gB := D.base.X.isGroupoid V.as.unop
  rw [commonClassifyingCell_app, commonClassifyingCell_app]
  exact classifying_general (a.commonFst c q).left (a.commonSnd c q).left (δ.common a c).left
    (a.commonFst c D.baseAction).left (a.commonSnd c D.baseAction).left (δ.stage a).left
    (δ.stage c).left (a.toQuotient q).left (c.toQuotient q).left D.map.left D.baseAction.left
    q.left (a.toQuotient D.baseAction).left (c.toQuotient D.baseAction).left
    (StackOver.twoFibreProductSnd q a.classifying).left
    (StackOver.twoFibreProductSnd D.baseAction a.classifying).left a.classifying.left
    (StackOver.twoFibreProductSnd q c.classifying).left
    (StackOver.twoFibreProductSnd D.baseAction c.classifying).left c.classifying.left
    D.overBT (twoFibreProductComm.{0, 1} q.left a.classifying.left)
    (twoFibreProductComm.{0, 1} q.left c.classifying.left)
    (twoFibreProductComm.{0, 1} D.baseAction.left a.classifying.left)
    (twoFibreProductComm.{0, 1} D.baseAction.left c.classifying.left)
    (δ.stageQuotient a) (δ.stageQuotient c) (δ.stageTorsor a) (δ.stageTorsor c)
    (twoFibreProductComm.{0, 1} (a.toQuotient q).left (c.toQuotient q).left)
    (twoFibreProductComm.{0, 1} (a.toQuotient D.baseAction).left
      (c.toQuotient D.baseAction).left)
    (δ.fstCell a c) (δ.sndCell a c) y₁ y₂ V x
    (inducedDiagram_stageCells_app D v d a V _) (inducedDiagram_stageCells_app D v d c V _)
    (inducedDiagram_commonCell_app D v d a c V x) (thin _ _) (thin _ _)

end HodgeAtoms
