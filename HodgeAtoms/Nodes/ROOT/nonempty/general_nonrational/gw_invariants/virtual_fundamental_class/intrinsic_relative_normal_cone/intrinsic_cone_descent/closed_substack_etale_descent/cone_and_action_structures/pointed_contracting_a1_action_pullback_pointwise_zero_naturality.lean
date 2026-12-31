module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m

public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack CategoricalPullback
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false
local notation "atTest(" f ", " T ")" => ((f).app ⟨op T⟩).toFunctor
local notation "fibre(" X ", " T ")" => (X).toSchPseudofunctor.obj ⟨op T⟩
set_option hygiene false in
local notation "over(" T ", " s ", " w ")" =>
  scalarOverAt (S := S) (X := Y) (Z := W) qY pY maps.2.1 maps.2.2 T s w

set_option backward.isDefEq.respectTransparency false in
/-- Package coherent objectwise zero comparisons as natural isomorphisms. -/
@[blueprint "pointed_contracting_a1_action_pullback_pointwise_zero_naturality"]
theorem PointedContractingA1Action.pullbackPointwiseZeroNaturality
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let D := actionDomain Y W qY pY
    let line := HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)
    let proj := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} line pY) qY
    let maps := A.pullbackMaps g pY gOver
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    ∀ (eProj : maps.1.1 ≫ first ≅ g ≫ A.zeroSection)
      (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        m T s ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s)
      (component : ∀ (T : Scheme.{u}) (w : fibre(W, T)),
        (m T 0).obj w ≅ (atTest(qY, T) ⋙ atTest(maps.1.1, T)).obj w),
    (∀ (T : Scheme.{u}) (z : fibre(W, T)),
      atTest(qY, T).map ((component T z).hom) ≫
        (maps.1.2.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(qY, T).obj z) =
          over(T, 0, z)) →
    (∀ (T : Scheme.{u}) (w : fibre(W, T)),
      atTest(first, T).map ((component T w).hom) ≫
        (eProj.hom.as.app ⟨op T⟩).toNatTrans.app w.snd =
      (mProj T 0).hom.app w ≫ (A.zeroIso T).hom.app w.fst ≫
        atTest(A.zeroSection, T).map w.iso.hom) →
    ∃ (zeroIso : ∀ (T : Scheme.{u}),
        m T 0 ≅ atTest(qY, T) ⋙ atTest(maps.1.1, T)),
      ∀ (T : Scheme.{u}) (w : fibre(W, T)),
        (zeroIso T).hom.app w = (component T w).hom := by
  intro W qY _D _line proj maps first m eProj mProj component hQY hTwo
  have hQY' : ∀ (T : Scheme.{u}) (z : fibre(W, T)),
      atTest(qY, T).map ((component T z).hom) ≫
        (maps.1.2.hom.as.app ⟨op T⟩).toNatTrans.app z.snd =
          over(T, 0, z) := fun T z => hQY T z
  have hQf : ∀ (T : Scheme.{u}) {a b : fibre(W, T)} (ψ : a ⟶ b),
      atTest(qY, T).map ψ = ψ.snd := by
    intro T a b ψ
    rfl
  have hFf : ∀ (T : Scheme.{u}) {a b : fibre(W, T)} (ψ : a ⟶ b),
      atTest(first, T).map ψ = ψ.fst := by
    intro T a b ψ
    rfl
  refine ⟨fun T => NatIso.ofComponents (fun w => component T w) (by
    intro w₁ w₂ f
    have hOver : atTest(qY, T).map ((m T 0).map f) ≫ over(T, 0, w₂) =
        over(T, 0, w₁) ≫ f.snd := by
      simpa [over, scalarOverAt, m, qY,
        TauCeti.Stack.twoFiberProduct.snd,
        scalarSectionOnTest,
        CategoricalPullback.π₂_map] using
        (maps.2.2.hom.as.app ⟨op T⟩).toNatTrans.naturality
          ((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T 0).map f)
    have hEn : (atTest(maps.1.1, T) ⋙ atTest(first, T)).map f.snd ≫
        (eProj.hom.as.app ⟨op T⟩).toNatTrans.app w₂.snd =
          (eProj.hom.as.app ⟨op T⟩).toNatTrans.app w₁.snd ≫
            (atTest(g, T) ⋙ atTest(A.zeroSection, T)).map f.snd := by
      have hn := (eProj.hom.as.app ⟨op T⟩).toNatTrans.naturality (f.snd)
      simp only [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor,
        Functor.comp_map] at hn
      exact hn
    have h12n : (atTest(maps.1.1, T) ⋙ atTest(qY, T)).map f.snd ≫
        (maps.1.2.hom.as.app ⟨op T⟩).toNatTrans.app w₂.snd =
          (maps.1.2.hom.as.app ⟨op T⟩).toNatTrans.app w₁.snd ≫ f.snd := by
      have hn := (maps.1.2.hom.as.app ⟨op T⟩).toNatTrans.naturality (f.snd)
      simp only [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor,
        Functor.comp_map] at hn
      exact hn
    have hTgt : atTest(first, T).map ((atTest(qY, T) ⋙ atTest(maps.1.1, T)).map f) =
        (atTest(maps.1.1, T) ⋙ atTest(first, T)).map f.snd := by
      simp only [Functor.comp_map, hQf]
    have hTgtY : atTest(qY, T).map ((atTest(qY, T) ⋙ atTest(maps.1.1, T)).map f) =
        (atTest(maps.1.1, T) ⋙ atTest(qY, T)).map f.snd := by
      simp only [Functor.comp_map, hQf]
    have hSrc : atTest(first, T).map ((m T 0).map f) =
        (m T 0 ⋙ atTest(first, T)).map f := by
      simp only [Functor.comp_map]
    have hFAm : (atTest(first, T) ⋙ A.m T 0).map f =
        (A.m T 0).map f.fst := by
      simp only [Functor.comp_map, hFf]
    have hTZ : (atTest(q, T) ⋙ atTest(A.zeroSection, T)).map f.fst =
        atTest(A.zeroSection, T).map (atTest(q, T).map f.fst) := by
      simp only [Functor.comp_map]
    have hGZ : (atTest(g, T) ⋙ atTest(A.zeroSection, T)).map f.snd =
        atTest(A.zeroSection, T).map (atTest(g, T).map f.snd) := by
      simp only [Functor.comp_map]
    have hMn' : (m T 0 ⋙ atTest(first, T)).map f ≫
        ((mProj T 0).hom.app w₂ ≫ (A.zeroIso T).hom.app w₂.fst ≫
          atTest(A.zeroSection, T).map w₂.iso.hom) =
          (mProj T 0).hom.app w₁ ≫ (atTest(first, T) ⋙ A.m T 0).map f ≫
            ((A.zeroIso T).hom.app w₂.fst ≫
              atTest(A.zeroSection, T).map w₂.iso.hom) := by
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ((A.zeroIso T).hom.app w₂.fst ≫
          atTest(A.zeroSection, T).map w₂.iso.hom)) ((mProj T 0).hom.naturality f)).trans
          (Category.assoc _ _ _))
    have hZn' : (A.m T 0).map f.fst ≫
        ((A.zeroIso T).hom.app w₂.fst ≫ atTest(A.zeroSection, T).map w₂.iso.hom) =
          (A.zeroIso T).hom.app w₁.fst ≫
            (atTest(q, T) ⋙ atTest(A.zeroSection, T)).map f.fst ≫
              atTest(A.zeroSection, T).map w₂.iso.hom := by
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (atTest(A.zeroSection, T).map w₂.iso.hom))
          ((A.zeroIso T).hom.naturality (f.fst))).trans (Category.assoc _ _ _))
    apply CategoricalPullback.hom_ext
    · -- first projection
      have hF : atTest(first, T).map ((m T 0).map f ≫ (component T w₂).hom) =
          atTest(first, T).map ((component T w₁).hom ≫
            (atTest(qY, T) ⋙ atTest(maps.1.1, T)).map f) := by
        apply (cancel_mono
          ((eProj.hom.as.app ⟨op T⟩).toNatTrans.app w₂.snd)).1
        calc
          atTest(first, T).map ((m T 0).map f ≫ (component T w₂).hom) ≫
              (eProj.hom.as.app ⟨op T⟩).toNatTrans.app w₂.snd
              = atTest(first, T).map ((m T 0).map f) ≫
                ((mProj T 0).hom.app w₂ ≫ (A.zeroIso T).hom.app w₂.fst ≫
                  atTest(A.zeroSection, T).map w₂.iso.hom) := by
                rw [Functor.map_comp, Category.assoc, hTwo T w₂]
          _ = (m T 0 ⋙ atTest(first, T)).map f ≫
                ((mProj T 0).hom.app w₂ ≫ (A.zeroIso T).hom.app w₂.fst ≫
                  atTest(A.zeroSection, T).map w₂.iso.hom) := by
                rw [hSrc]
          _ = (mProj T 0).hom.app w₁ ≫ (atTest(first, T) ⋙ A.m T 0).map f ≫
                ((A.zeroIso T).hom.app w₂.fst ≫
                  atTest(A.zeroSection, T).map w₂.iso.hom) := by
                rw [hMn']
          _ = (mProj T 0).hom.app w₁ ≫ (A.m T 0).map f.fst ≫
                ((A.zeroIso T).hom.app w₂.fst ≫
                  atTest(A.zeroSection, T).map w₂.iso.hom) := by
                rw [hFAm]
          _ = (mProj T 0).hom.app w₁ ≫ (A.zeroIso T).hom.app w₁.fst ≫
                atTest(A.zeroSection, T).map
                  (atTest(q, T).map f.fst ≫ w₂.iso.hom) := by
                rw [hZn', hTZ, ← Functor.map_comp]
          _ = (mProj T 0).hom.app w₁ ≫ (A.zeroIso T).hom.app w₁.fst ≫
                atTest(A.zeroSection, T).map
                  (w₁.iso.hom ≫ atTest(g, T).map f.snd) := by
                rw [f.w]
          _ = ((mProj T 0).hom.app w₁ ≫ (A.zeroIso T).hom.app w₁.fst ≫
                atTest(A.zeroSection, T).map w₁.iso.hom) ≫
                  (atTest(g, T) ⋙ atTest(A.zeroSection, T)).map f.snd := by
                rw [Functor.map_comp, ← hGZ, Category.assoc, Category.assoc]
          _ = atTest(first, T).map (component T w₁).hom ≫
                ((eProj.hom.as.app ⟨op T⟩).toNatTrans.app w₁.snd ≫
                  (atTest(g, T) ⋙ atTest(A.zeroSection, T)).map f.snd) := by
                rw [← hTwo T w₁, Category.assoc]
          _ = atTest(first, T).map ((component T w₁).hom ≫
                (atTest(qY, T) ⋙ atTest(maps.1.1, T)).map f) ≫
                  (eProj.hom.as.app ⟨op T⟩).toNatTrans.app w₂.snd := by
                rw [← hEn, ← hTgt, ← Category.assoc, ← Functor.map_comp]
      exact hF
    · -- second projection
      have hS : atTest(qY, T).map ((m T 0).map f ≫ (component T w₂).hom) =
          atTest(qY, T).map ((component T w₁).hom ≫
            (atTest(qY, T) ⋙ atTest(maps.1.1, T)).map f) := by
        apply (cancel_mono
          ((maps.1.2.hom.as.app ⟨op T⟩).toNatTrans.app w₂.snd)).1
        calc
          atTest(qY, T).map ((m T 0).map f ≫ (component T w₂).hom) ≫
              (maps.1.2.hom.as.app ⟨op T⟩).toNatTrans.app w₂.snd
              = atTest(qY, T).map ((m T 0).map f) ≫ over(T, 0, w₂) := by
                rw [Functor.map_comp, Category.assoc, hQY' T w₂]
          _ = over(T, 0, w₁) ≫ f.snd := hOver
          _ = atTest(qY, T).map (component T w₁).hom ≫
                ((maps.1.2.hom.as.app ⟨op T⟩).toNatTrans.app w₁.snd ≫ f.snd) := by
                rw [← hQY' T w₁, Category.assoc]
          _ = atTest(qY, T).map (component T w₁).hom ≫
                (atTest(qY, T).map ((atTest(qY, T) ⋙ atTest(maps.1.1, T)).map f) ≫
                  (maps.1.2.hom.as.app ⟨op T⟩).toNatTrans.app w₂.snd) := by
                rw [← h12n, ← hTgtY]
          _ = atTest(qY, T).map ((component T w₁).hom ≫
                (atTest(qY, T) ⋙ atTest(maps.1.1, T)).map f) ≫
                  (maps.1.2.hom.as.app ⟨op T⟩).toNatTrans.app w₂.snd := by
                rw [← Category.assoc, ← Functor.map_comp]
      exact hS), fun T w => by simp⟩

end HodgeAtoms.Cones

