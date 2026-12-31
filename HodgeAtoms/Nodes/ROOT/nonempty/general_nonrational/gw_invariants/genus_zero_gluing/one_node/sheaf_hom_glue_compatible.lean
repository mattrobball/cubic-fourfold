module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.sheaf_hom_glue_section

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
universe u v

/-- One side of the compatibility of the values of the `θ` at chosen
sections: restricting the `i`-th value along a map into the `i`-th
pullback scheme is the corresponding composite through any lift whose
first and second components are the canonical ones. -/
theorem sheafHomGlue_compatible_side {T S W V PB : Scheme.{u}}
    {F X : SchemePresheaf.{u}}
    (πF : F ⟶ yoneda.obj T) (φ : S ⟶ T) (θS : pullback πF (yoneda.map φ) ⟶ X)
    {p : PB ⟶ W} {sndPB : PB ⟶ S} {x : F.obj (op W)}
    {secS : (pullback πF (yoneda.map φ)).obj (op PB)}
    (hsecfst : (pullback.fst πF (yoneda.map φ)).app (op PB) secS = F.map p.op x)
    (hsecsnd : (pullback.snd πF (yoneda.map φ)).app (op PB) secS = sndPB)
    (r : V ⟶ PB) (q : V ⟶ T) (g : V ⟶ S) (hg2 : g = r ≫ sndPB)
    (Φ : pullback πF (yoneda.map q) ⟶ pullback πF (yoneda.map φ))
    (hΦfst : Φ ≫ pullback.fst πF (yoneda.map φ) = pullback.fst πF (yoneda.map q))
    (hΦsnd : Φ ≫ pullback.snd πF (yoneda.map φ) =
      pullback.snd πF (yoneda.map q) ≫ yoneda.map g)
    {s₀ : (pullback πF (yoneda.map q)).obj (op V)}
    (hs₀fst : (pullback.fst πF (yoneda.map q)).app (op V) s₀ = F.map (r ≫ p).op x)
    (hs₀snd : (pullback.snd πF (yoneda.map q)).app (op V) s₀ = 𝟙 V) :
    X.map r.op (θS.app (op PB) secS) = (Φ ≫ θS).app (op V) s₀ := by
  have hmapsec : (pullback πF (yoneda.map φ)).map r.op secS = Φ.app (op V) s₀ := by
    apply sheafHomGlue_section_ext πF φ
    · calc (pullback.fst πF (yoneda.map φ)).app (op V) ((pullback πF (yoneda.map φ)).map r.op secS)
          = F.map (r ≫ p).op x := by
            rw [NatTrans.naturality_apply, hsecfst, op_comp,
              CategoryTheory.Functor.map_comp]<;> rfl
        _ = (pullback.fst πF (yoneda.map q)).app (op V) s₀ := hs₀fst.symm
        _ = (pullback.fst πF (yoneda.map φ)).app (op V) (Φ.app (op V) s₀) := by
            have hh := congrFun (congrArg
              (fun ψ : pullback πF (yoneda.map q) ⟶ F =>
                ⇑(ConcreteCategory.hom (ψ.app (op V)))) hΦfst) s₀
            simpa only [NatTrans.comp_app, CategoryTheory.hom_comp,
              Function.comp_apply] using hh.symm
    · calc (pullback.snd πF (yoneda.map φ)).app (op V) ((pullback πF (yoneda.map φ)).map r.op secS)
          = r ≫ sndPB := by
            rw [NatTrans.naturality_apply, hsecsnd]<;> rfl
        _ = g := hg2.symm
        _ = (pullback.snd πF (yoneda.map φ)).app (op V) (Φ.app (op V) s₀) := by
            have hh := congrFun (congrArg
              (fun ψ : pullback πF (yoneda.map q) ⟶ yoneda.obj S =>
                ⇑(ConcreteCategory.hom (ψ.app (op V)))) hΦsnd) s₀
            simp only [NatTrans.comp_app, CategoryTheory.hom_comp,
              Function.comp_apply, hs₀snd] at hh
            have e : g = (yoneda.map g).app (op V) (𝟙 V) := by
              show g = (𝟙 V ≫ g)
              rw [Category.id_comp]
            exact e.trans hh.symm
  calc X.map r.op (θS.app (op PB) secS)
      = θS.app (op V) ((pullback πF (yoneda.map φ)).map r.op secS) :=
        (NatTrans.naturality_apply θS _ _).symm
    _ = θS.app (op V) (Φ.app (op V) s₀) := by rw [hmapsec]
    _ = (Φ ≫ θS).app (op V) s₀ := rfl

/-- The values of the `θ` at chosen sections over the pullback schemes
are compatible over the double pullback. -/
theorem sheafHomGlue_compatible {T : Scheme.{u}} {ι : Type v} {U : ι → Scheme.{u}}
    (f : ∀ i, U i ⟶ T)
    {F X : SchemePresheaf.{u}} (πF : F ⟶ yoneda.obj T)
    (θ : ∀ i, pullback πF (yoneda.map (f i)) ⟶ X)
    (hcompat : ∀ (V : Scheme.{u}) (q : V ⟶ T) (i k : ι) (g : V ⟶ U i) (h : V ⟶ U k)
        (hg : g ≫ f i = q) (hh : h ≫ f k = q),
      pullback.lift (pullback.fst πF (yoneda.map q)) (pullback.snd πF (yoneda.map q) ≫ yoneda.map g)
        (by rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hg]) ≫ θ i =
      pullback.lift (pullback.fst πF (yoneda.map q)) (pullback.snd πF (yoneda.map q) ≫ yoneda.map h)
        (by rw [pullback.condition, Category.assoc, ← yoneda.map_comp, hh]) ≫ θ k)
    (sec : ∀ (W : Scheme.{u}) (x : F.obj (op W)) (i : ι),
      (pullback πF (yoneda.map (f i))).obj
        (op (pullback (πF.app (op W) x) (f i))))
    (hsecfst : ∀ (W : Scheme.{u}) (x : F.obj (op W)) (i : ι),
      (pullback.fst πF (yoneda.map (f i))).app
          (op (pullback (πF.app (op W) x) (f i))) (sec W x i) =
        F.map (pullback.fst (πF.app (op W) x) (f i)).op x)
    (hsecsnd : ∀ (W : Scheme.{u}) (x : F.obj (op W)) (i : ι),
      (pullback.snd πF (yoneda.map (f i))).app
          (op (pullback (πF.app (op W) x) (f i))) (sec W x i) =
        pullback.snd (πF.app (op W) x) (f i)) :
    ∀ (W : Scheme.{u}) (x : F.obj (op W)) (i j : ι),
      X.map (pullback.fst (pullback.fst (πF.app (op W) x) (f i))
          (pullback.fst (πF.app (op W) x) (f j))).op
          ((θ i).app _ (sec W x i)) =
        X.map (pullback.snd (pullback.fst (πF.app (op W) x) (f i))
          (pullback.fst (πF.app (op W) x) (f j))).op
          ((θ j).app _ (sec W x j)) := by
  intro W x i j
  set pᵢ : pullback (πF.app (op W) x) (f i) ⟶ W := pullback.fst _ _ with hpᵢ
  set pⱼ : pullback (πF.app (op W) x) (f j) ⟶ W := pullback.fst _ _ with hpⱼ
  set V : Scheme.{u} := pullback pᵢ pⱼ with hV
  set qV : V ⟶ T := pullback.fst pᵢ pⱼ ≫ pᵢ ≫ πF.app (op W) x with hqV
  have hg : (pullback.fst pᵢ pⱼ ≫ pullback.snd (πF.app (op W) x) (f i)) ≫ f i = qV :=
    calc (pullback.fst pᵢ pⱼ ≫ pullback.snd (πF.app (op W) x) (f i)) ≫ f i
        = pullback.fst pᵢ pⱼ ≫ (pullback.snd (πF.app (op W) x) (f i) ≫ f i) :=
          Category.assoc _ _ _
      _ = pullback.fst pᵢ pⱼ ≫ (pᵢ ≫ πF.app (op W) x) := by
          rw [← pullback.condition]<;> rfl
      _ = qV := rfl
  have hh : (pullback.snd pᵢ pⱼ ≫ pullback.snd (πF.app (op W) x) (f j)) ≫ f j = qV :=
    calc (pullback.snd pᵢ pⱼ ≫ pullback.snd (πF.app (op W) x) (f j)) ≫ f j
        = pullback.snd pᵢ pⱼ ≫ (pullback.snd (πF.app (op W) x) (f j) ≫ f j) :=
          Category.assoc _ _ _
      _ = pullback.snd pᵢ pⱼ ≫ (pⱼ ≫ πF.app (op W) x) := by
          rw [← pullback.condition]<;> rfl
      _ = (pullback.snd pᵢ pⱼ ≫ pⱼ) ≫ πF.app (op W) x := (Category.assoc _ _ _).symm
      _ = (pullback.fst pᵢ pⱼ ≫ pᵢ) ≫ πF.app (op W) x := by
          rw [← pullback.condition]
      _ = pullback.fst pᵢ pⱼ ≫ (pᵢ ≫ πF.app (op W) x) := Category.assoc _ _ _
      _ = qV := rfl
  have hcompat' := hcompat V qV i j
    (pullback.fst pᵢ pⱼ ≫ pullback.snd (πF.app (op W) x) (f i))
    (pullback.snd pᵢ pⱼ ≫ pullback.snd (πF.app (op W) x) (f j)) hg hh
  have hh0 : (pullback.fst pᵢ pⱼ ≫ pᵢ) ≫ πF.app (op W) x = 𝟙 V ≫ qV := by
    rw [Category.id_comp, hqV, Category.assoc]
  obtain ⟨sV, hsVfst, hsV2⟩ := sheafHomGlue_sectionExists πF qV x
    (pullback.fst pᵢ pⱼ ≫ pᵢ) (𝟙 V) hh0
  have hs₀fstj : (pullback.fst πF (yoneda.map qV)).app (op V) sV =
      F.map (pullback.snd pᵢ pⱼ ≫ pⱼ).op x := by
    rw [hsVfst, pullback.condition]
  have hi := sheafHomGlue_compatible_side πF (f i) (θ i)
    (hsecfst W x i) (hsecsnd W x i)
    (pullback.fst pᵢ pⱼ) qV
    (pullback.fst pᵢ pⱼ ≫ pullback.snd (πF.app (op W) x) (f i)) rfl
    (pullback.lift (pullback.fst πF (yoneda.map qV))
      (pullback.snd πF (yoneda.map qV) ≫
        yoneda.map (pullback.fst pᵢ pⱼ ≫ pullback.snd (πF.app (op W) x) (f i)))
      (by rw [pullback.condition, Category.assoc, ← CategoryTheory.Functor.map_comp, hg]))
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) hsVfst hsV2
  have hj := sheafHomGlue_compatible_side πF (f j) (θ j)
    (hsecfst W x j) (hsecsnd W x j)
    (pullback.snd pᵢ pⱼ) qV
    (pullback.snd pᵢ pⱼ ≫ pullback.snd (πF.app (op W) x) (f j)) rfl
    (pullback.lift (pullback.fst πF (yoneda.map qV))
      (pullback.snd πF (yoneda.map qV) ≫
        yoneda.map (pullback.snd pᵢ pⱼ ≫ pullback.snd (πF.app (op W) x) (f j)))
      (by rw [pullback.condition, Category.assoc, ← CategoryTheory.Functor.map_comp, hh]))
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) hs₀fstj hsV2
  calc X.map (pullback.fst pᵢ pⱼ).op ((θ i).app _ (sec W x i))
      = ((pullback.lift (pullback.fst πF (yoneda.map qV))
          (pullback.snd πF (yoneda.map qV) ≫
            yoneda.map (pullback.fst pᵢ pⱼ ≫ pullback.snd (πF.app (op W) x) (f i)))
          (by rw [pullback.condition, Category.assoc, ← CategoryTheory.Functor.map_comp, hg])) ≫
            θ i).app _ sV := hi
    _ = ((pullback.lift (pullback.fst πF (yoneda.map qV))
          (pullback.snd πF (yoneda.map qV) ≫
            yoneda.map (pullback.snd pᵢ pⱼ ≫ pullback.snd (πF.app (op W) x) (f j)))
          (by rw [pullback.condition, Category.assoc, ← CategoryTheory.Functor.map_comp, hh])) ≫
            θ j).app _ sV := by
        have hh2 := congrFun (congrArg
          (fun ψ : pullback πF (yoneda.map qV) ⟶ X =>
            ⇑(ConcreteCategory.hom (ψ.app (op V)))) hcompat') sV
        simpa only [NatTrans.comp_app, CategoryTheory.hom_comp,
          Function.comp_apply] using hh2
    _ = X.map (pullback.snd pᵢ pⱼ).op ((θ j).app _ (sec W x j)) := hj.symm

end HodgeAtoms
