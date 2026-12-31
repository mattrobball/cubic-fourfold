module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.fibre_projection

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped CategoryTheory.Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Obj" f:max t:max => (Pseudofunctor.StrongTrans.app f t).toFunctor
set_option quotPrecheck false in
local notation "Eval" e:max t:max => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e t)

set_option backward.isDefEq.respectTransparency false in
/-- In the base change of q along p followed by q, the projected point
of the map induced by a section depends only on the first coordinate. -/
theorem affineObstruction_project_action {U S T K : SchPseudofunctor.{u}}
    (q : U ⟶ S) (p a : T ⟶ U) (εq : a ≫ q ≅ p ≫ q)
    (d b : K ⟶ T) (c : d ≫ p ≅ b ≫ p)
    (x : T ⟶ TauCeti.Stack.twoFiberProduct.{u+1,u} q (p ≫ q))
    (m : K ⟶ TauCeti.Stack.twoFiberProduct.{u+1,u} q (p ≫ q)) :
    let θ := εq ≪≫ (λ_ (p ≫ q)).symm
    let δ := (α_ d a q) ≪≫ Bicategory.whiskerLeftIso d εq ≪≫
      (α_ d p q).symm ≪≫ Bicategory.whiskerRightIso c q ≪≫ (α_ b p q)
    ∀
    (lx : x ≫ TauCeti.Stack.twoFiberProduct.fst.{u+1,u} q (p ≫ q) ≅ a)
    (rx : x ≫ TauCeti.Stack.twoFiberProduct.snd.{u+1,u} q (p ≫ q) ≅ 𝟙 T)
    (_hx : lx.hom ▷ q ≫ θ.hom =
      (α_ x (TauCeti.Stack.twoFiberProduct.fst.{u+1,u} q (p ≫ q)) q).hom ≫
        x ◁ (twoFibreProductComm.{u,u+1} q (p ≫ q)).hom ≫
        (α_ x (TauCeti.Stack.twoFiberProduct.snd.{u+1,u} q (p ≫ q)) (p ≫ q)).inv ≫
        rx.hom ▷ (p ≫ q))
    (lm : m ≫ TauCeti.Stack.twoFiberProduct.fst.{u+1,u} q (p ≫ q) ≅ d ≫ a)
    (rm : m ≫ TauCeti.Stack.twoFiberProduct.snd.{u+1,u} q (p ≫ q) ≅ b)
    (_hm : lm.hom ▷ q ≫ δ.hom =
      (α_ m (TauCeti.Stack.twoFiberProduct.fst.{u+1,u} q (p ≫ q)) q).hom ≫
        m ◁ (twoFibreProductComm.{u,u+1} q (p ≫ q)).hom ≫
        (α_ m (TauCeti.Stack.twoFiberProduct.snd.{u+1,u} q (p ≫ q)) (p ≫ q)).inv ≫
        rm.hom ▷ (p ≫ q))
    (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (z : K.obj t),
    let Q := Obj q t
    let P := Obj p t
    let G := affineObstruction_fibreProjection Q P
    Nonempty (G.obj ((Obj m t).obj z) ≅ G.obj ((Obj x t).obj ((Obj d t).obj z))) := by
  intro θ δ lx rx hx lm rm hm t z Q P G
  obtain ⟨em⟩ := affineObstruction_project_point q p m (d ≫ a) b δ lm rm hm t z
  obtain ⟨ex⟩ := affineObstruction_project_point q p x a (𝟙 T) θ lx rx hx t ((Obj d t).obj z)
  refine ⟨em ≪≫ ?_ ≪≫ ex.symm⟩
  refine CategoricalPullback.mkIso (Iso.refl _) ((Eval c t).app z).symm ?_
  change Q.map (𝟙 _) ≫ (Eval θ t).hom.app _ =
    (Eval δ t).hom.app z ≫ Q.map ((Eval c t).inv.app z)
  simp only [Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv,
    Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv]
  let k := (Eval c t).app z
  let j := (Eval εq t).app ((Obj d t).obj z)
  have hk : k.hom = (c.hom.as.app t).toNatTrans.app z := by
    change (Eval c t).hom.app z = _
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  have hk' : k.inv = (c.inv.as.app t).toNatTrans.app z := by
    change (Eval c t).inv.app z = _
    rw [Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
  have hj : j.hom = (εq.hom.as.app t).toNatTrans.app ((Obj d t).obj z) := by
    change (Eval εq t).hom.app _ = _
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  change Q.map (𝟙 _) ≫ (εq.hom.as.app t).toNatTrans.app ((Obj d t).obj z) ≫ 𝟙 _ =
    (𝟙 _ ≫ (εq.hom.as.app t).toNatTrans.app ((Obj d t).obj z) ≫ 𝟙 _ ≫
      Q.map ((c.hom.as.app t).toNatTrans.app z) ≫ 𝟙 _) ≫ Q.map ((c.inv.as.app t).toNatTrans.app z)
  erw [← hk, ← hk', ← hj]
  simp
  exact (Category.comp_id j.hom).symm

set_option backward.isDefEq.respectTransparency false in
/-- The tautological section gives isomorphic projected points whenever
the two arguments agree after p. -/
theorem affineObstruction_project_retract {U S T : SchPseudofunctor.{u}}
    (q : U ⟶ S) (p : T ⟶ U)
    (x : T ⟶ TauCeti.Stack.twoFiberProduct.{u+1,u} q (p ≫ q)) :
    let θ := (λ_ (p ≫ q)).symm
    ∀
    (lx : x ≫ TauCeti.Stack.twoFiberProduct.fst.{u+1,u} q (p ≫ q) ≅ p)
    (rx : x ≫ TauCeti.Stack.twoFiberProduct.snd.{u+1,u} q (p ≫ q) ≅ 𝟙 T)
    (_hx : lx.hom ▷ q ≫ θ.hom =
      (α_ x (TauCeti.Stack.twoFiberProduct.fst.{u+1,u} q (p ≫ q)) q).hom ≫
        x ◁ (twoFibreProductComm.{u,u+1} q (p ≫ q)).hom ≫
        (α_ x (TauCeti.Stack.twoFiberProduct.snd.{u+1,u} q (p ≫ q)) (p ≫ q)).inv ≫
        rx.hom ▷ (p ≫ q))
    (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (z w : T.obj t),
    let P := Obj p t
    let G := affineObstruction_fibreProjection (Obj q t) P
    (P.obj z ≅ P.obj w) →
    Nonempty (G.obj ((Obj x t).obj z) ≅ G.obj ((Obj x t).obj w)) := by
  intro θ lx rx hx t z w P G k
  obtain ⟨ez⟩ := affineObstruction_project_point q p x p (𝟙 T) θ lx rx hx t z
  obtain ⟨ew⟩ := affineObstruction_project_point q p x p (𝟙 T) θ lx rx hx t w
  refine ⟨ez ≪≫ ?_ ≪≫ ew.symm⟩
  refine CategoricalPullback.mkIso k k ?_
  change (Obj q t).map k.hom ≫ (Eval θ t).hom.app w =
    (Eval θ t).hom.app z ≫ (Obj q t).map k.hom
  simp only [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  change (Obj q t).map k.hom ≫ 𝟙 _ = 𝟙 _ ≫ (Obj q t).map k.hom
  rw [Category.comp_id, Category.id_comp]

end HodgeAtoms.Stack
