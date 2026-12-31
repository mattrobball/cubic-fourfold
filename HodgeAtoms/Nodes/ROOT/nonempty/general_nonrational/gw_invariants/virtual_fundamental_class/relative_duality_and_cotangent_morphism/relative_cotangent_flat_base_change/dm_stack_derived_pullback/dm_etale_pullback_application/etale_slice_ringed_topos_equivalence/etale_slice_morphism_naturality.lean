module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack
universe u
attribute [local instance] CategoryTheory.uliftCategory
/-- For a Deligne–Mumford stack X and an étale chart (V,v), let g be an arrow from (W,q) to (W′,q′) in (h_V)_et. Applying v_T to the compatibility isomorphism of g at each test scheme T and point x gives a modification from v ∘ q to v ∘ q′ after the underlying map of g. In particular these whiskered components satisfy the étale-site morphism naturality square for each f:T′→T. -/
@[blueprint "etale_slice_morphism_naturality"]
theorem sliceChartMorphismNaturality {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    {Q R : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor}
    (g : EtaleSiteHom Q R)
    {T T' : Scheme.{u}ᵒᵖ} (f : T ⟶ T') (x : Q.V.obj.obj T) :
    ((Q.v.vcomp U.v).naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
      (X.toSchPseudofunctor.map f.toLoc).toFunctor.map
        ((U.v.app ⟨T⟩).toFunctor.mapIso (g.α T x)).hom =
      ((U.v.app ⟨T'⟩).toFunctor.mapIso (g.α T' (Q.V.obj.map f x))).hom ≫
      ((R.v.vcomp U.v).app ⟨T'⟩).toFunctor.map
        (⟨NatTrans.naturality_apply g.φ.hom f x⟩ :
          ULift.up (Discrete.mk (g.φ.hom.app T' (Q.V.obj.map f x))) ⟶
          ULift.up (Discrete.mk (R.V.obj.map f (g.φ.hom.app T x)))) ≫
      ((R.v.vcomp U.v).naturality f.toLoc).hom.toNatTrans.app
        (ULift.up (Discrete.mk (g.φ.hom.app T x))) := by
  have vcompNat : ∀ {F G H : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u, u + 1}} (η : F.StrongTrans G) (θ : G.StrongTrans H) {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b) (x : F.obj a), ((Pseudofunctor.StrongTrans.vcomp η θ).naturality f).hom.toNatTrans.app x = (θ.app b).toFunctor.map ((η.naturality f).hom.toNatTrans.app x) ≫ (θ.naturality f).hom.toNatTrans.app ((η.app a).toFunctor.obj x) := by
    intro F G H η θ a b f x
    simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax_naturality, Oplax.StrongTrans.vcomp_naturality_hom]
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.associator_inv_app, Cat.associator_hom_app, Cat.associator_inv_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, Category.id_comp, Category.comp_id, eqToHom_refl, Category.id_comp]
    rfl
  have hα := g.α_naturality f x
  have hL := vcompNat Q.v U.v f.toLoc (ULift.up (Discrete.mk x))
  have hR := vcompNat R.v U.v f.toLoc (ULift.up (Discrete.mk (g.φ.hom.app T x)))
  let φφ : ULift.up (Discrete.mk (g.φ.hom.app T' (Q.V.obj.map f x))) ⟶ ULift.up (Discrete.mk (R.V.obj.map f (g.φ.hom.app T x))) := ⟨NatTrans.naturality_apply g.φ.hom f x⟩
  have hmid0 : ((R.v.vcomp U.v).app ⟨T'⟩).toFunctor.map φφ = (U.v.app ⟨T'⟩).toFunctor.map ((R.v.app ⟨T'⟩).toFunctor.map φφ) := by
    have vcompApp : ∀ {F G H : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u, u + 1}} (η : F.StrongTrans G) (θ : G.StrongTrans H) (b : LocallyDiscrete Scheme.{u}ᵒᵖ) {y z : F.obj b} (k : y ⟶ z), ((Pseudofunctor.StrongTrans.vcomp η θ).app b).toFunctor.map k = (θ.app b).toFunctor.map ((η.app b).toFunctor.map k) := by
      intro F G H η θ b y z k; rfl
    exact vcompApp R.v U.v ⟨T'⟩ φφ
  have hUnat0 := NatTrans.naturality (U.v.naturality f.toLoc).hom.toNatTrans (g.α T x).hom
  have hUnat : (U.v.naturality f.toLoc).hom.toNatTrans.app ((Q.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) ≫ (X.toSchPseudofunctor.map f.toLoc).toFunctor.map ((U.v.app ⟨T⟩).toFunctor.map (g.α T x).hom) = (U.v.app ⟨T'⟩).toFunctor.map (((ofAlgSpace U.V).toSchPseudofunctor.map f.toLoc).toFunctor.map (g.α T x).hom) ≫ (U.v.naturality f.toLoc).hom.toNatTrans.app ((R.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (g.φ.hom.app T x)))) := hUnat0.symm
  have e1 : ((U.v.app ⟨T⟩).toFunctor.mapIso (g.α T x)).hom = (U.v.app ⟨T⟩).toFunctor.map (g.α T x).hom := rfl
  have e2 : ((U.v.app ⟨T'⟩).toFunctor.mapIso (g.α T' (Q.V.obj.map f x))).hom = (U.v.app ⟨T'⟩).toFunctor.map (g.α T' (Q.V.obj.map f x)).hom := rfl
  have step1 : ((Q.v.vcomp U.v).naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫ (X.toSchPseudofunctor.map f.toLoc).toFunctor.map ((U.v.app ⟨T⟩).toFunctor.mapIso (g.α T x)).hom = ((U.v.app ⟨T'⟩).toFunctor.map ((Q.v.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x))) ≫ (U.v.naturality f.toLoc).hom.toNatTrans.app ((Q.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)))) ≫ (X.toSchPseudofunctor.map f.toLoc).toFunctor.map ((U.v.app ⟨T⟩).toFunctor.map (g.α T x).hom) := by
    rw [hL, e1]
    rfl
  have step2 : ((U.v.app ⟨T'⟩).toFunctor.map ((Q.v.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x))) ≫ (U.v.naturality f.toLoc).hom.toNatTrans.app ((Q.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)))) ≫ (X.toSchPseudofunctor.map f.toLoc).toFunctor.map ((U.v.app ⟨T⟩).toFunctor.map (g.α T x).hom) = (U.v.app ⟨T'⟩).toFunctor.map ((Q.v.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x))) ≫ ((U.v.naturality f.toLoc).hom.toNatTrans.app ((Q.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) ≫ (X.toSchPseudofunctor.map f.toLoc).toFunctor.map ((U.v.app ⟨T⟩).toFunctor.map (g.α T x).hom)) := Category.assoc _ _ _
  have step3 : (U.v.app ⟨T'⟩).toFunctor.map ((Q.v.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x))) ≫ ((U.v.naturality f.toLoc).hom.toNatTrans.app ((Q.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) ≫ (X.toSchPseudofunctor.map f.toLoc).toFunctor.map ((U.v.app ⟨T⟩).toFunctor.map (g.α T x).hom)) = (U.v.app ⟨T'⟩).toFunctor.map ((Q.v.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x))) ≫ (((U.v.app ⟨T'⟩).toFunctor.map (((ofAlgSpace U.V).toSchPseudofunctor.map f.toLoc).toFunctor.map (g.α T x).hom)) ≫ (U.v.naturality f.toLoc).hom.toNatTrans.app ((R.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (g.φ.hom.app T x))))) := by
    rw [hUnat]
  have step4 : (U.v.app ⟨T'⟩).toFunctor.map ((Q.v.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x))) ≫ (((U.v.app ⟨T'⟩).toFunctor.map (((ofAlgSpace U.V).toSchPseudofunctor.map f.toLoc).toFunctor.map (g.α T x).hom)) ≫ (U.v.naturality f.toLoc).hom.toNatTrans.app ((R.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (g.φ.hom.app T x))))) = (((U.v.app ⟨T'⟩).toFunctor.map ((Q.v.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x))) ≫ ((U.v.app ⟨T'⟩).toFunctor.map (((ofAlgSpace U.V).toSchPseudofunctor.map f.toLoc).toFunctor.map (g.α T x).hom))) ≫ (U.v.naturality f.toLoc).hom.toNatTrans.app ((R.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (g.φ.hom.app T x))))) := (Category.assoc _ _ _).symm
  have step5 : ((U.v.app ⟨T'⟩).toFunctor.map ((Q.v.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x))) ≫ ((U.v.app ⟨T'⟩).toFunctor.map (((ofAlgSpace U.V).toSchPseudofunctor.map f.toLoc).toFunctor.map (g.α T x).hom))) ≫ (U.v.naturality f.toLoc).hom.toNatTrans.app ((R.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (g.φ.hom.app T x)))) = ((U.v.app ⟨T'⟩).toFunctor.map ((Q.v.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫ (((ofAlgSpace U.V).toSchPseudofunctor.map f.toLoc).toFunctor.map (g.α T x).hom))) ≫ (U.v.naturality f.toLoc).hom.toNatTrans.app ((R.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (g.φ.hom.app T x)))) := by
    have hc : ((U.v.app ⟨T'⟩).toFunctor.map ((Q.v.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x))) ≫ ((U.v.app ⟨T'⟩).toFunctor.map (((ofAlgSpace U.V).toSchPseudofunctor.map f.toLoc).toFunctor.map (g.α T x).hom))) = ((U.v.app ⟨T'⟩).toFunctor.map ((Q.v.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫ (((ofAlgSpace U.V).toSchPseudofunctor.map f.toLoc).toFunctor.map (g.α T x).hom))) := (Functor.map_comp (U.v.app ⟨T'⟩).toFunctor _ _).symm
    rw [hc]
  have step6 : ((U.v.app ⟨T'⟩).toFunctor.map ((Q.v.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫ (((ofAlgSpace U.V).toSchPseudofunctor.map f.toLoc).toFunctor.map (g.α T x).hom))) ≫ (U.v.naturality f.toLoc).hom.toNatTrans.app ((R.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (g.φ.hom.app T x)))) = ((U.v.app ⟨T'⟩).toFunctor.map ((g.α T' (Q.V.obj.map f x)).hom ≫ ((R.v.app ⟨T'⟩).toFunctor.map φφ ≫ (R.v.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (g.φ.hom.app T x)))))) ≫ (U.v.naturality f.toLoc).hom.toNatTrans.app ((R.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (g.φ.hom.app T x)))) := by
    have hd : ((Q.v.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫ (((ofAlgSpace U.V).toSchPseudofunctor.map f.toLoc).toFunctor.map (g.α T x).hom)) = ((g.α T' (Q.V.obj.map f x)).hom ≫ ((R.v.app ⟨T'⟩).toFunctor.map φφ ≫ (R.v.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (g.φ.hom.app T x))))) := hα
    rw [hd]
    rfl
  have step7 : ((U.v.app ⟨T'⟩).toFunctor.map ((g.α T' (Q.V.obj.map f x)).hom ≫ ((R.v.app ⟨T'⟩).toFunctor.map φφ ≫ (R.v.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (g.φ.hom.app T x)))))) ≫ (U.v.naturality f.toLoc).hom.toNatTrans.app ((R.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (g.φ.hom.app T x)))) = (((U.v.app ⟨T'⟩).toFunctor.map (g.α T' (Q.V.obj.map f x)).hom ≫ ((U.v.app ⟨T'⟩).toFunctor.map ((R.v.app ⟨T'⟩).toFunctor.map φφ ≫ (R.v.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (g.φ.hom.app T x)))))) ≫ (U.v.naturality f.toLoc).hom.toNatTrans.app ((R.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (g.φ.hom.app T x))))) := by
    rw [Functor.map_comp]
  have step8 : (((U.v.app ⟨T'⟩).toFunctor.map (g.α T' (Q.V.obj.map f x)).hom ≫ ((U.v.app ⟨T'⟩).toFunctor.map ((R.v.app ⟨T'⟩).toFunctor.map φφ ≫ (R.v.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (g.φ.hom.app T x)))))) ≫ (U.v.naturality f.toLoc).hom.toNatTrans.app ((R.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (g.φ.hom.app T x))))) = (((U.v.app ⟨T'⟩).toFunctor.map (g.α T' (Q.V.obj.map f x)).hom ≫ ((U.v.app ⟨T'⟩).toFunctor.map ((R.v.app ⟨T'⟩).toFunctor.map φφ))) ≫ ((U.v.app ⟨T'⟩).toFunctor.map ((R.v.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (g.φ.hom.app T x))))) ≫ (U.v.naturality f.toLoc).hom.toNatTrans.app ((R.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (g.φ.hom.app T x))))) := by
    have hf : ((U.v.app ⟨T'⟩).toFunctor.map ((R.v.app ⟨T'⟩).toFunctor.map φφ ≫ (R.v.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (g.φ.hom.app T x))))) = ((U.v.app ⟨T'⟩).toFunctor.map ((R.v.app ⟨T'⟩).toFunctor.map φφ)) ≫ ((U.v.app ⟨T'⟩).toFunctor.map ((R.v.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (g.φ.hom.app T x))))) := Functor.map_comp _ _ _
    rw [hf]
    simp only [Category.assoc]
  have step9 : (((U.v.app ⟨T'⟩).toFunctor.map (g.α T' (Q.V.obj.map f x)).hom ≫ ((U.v.app ⟨T'⟩).toFunctor.map ((R.v.app ⟨T'⟩).toFunctor.map φφ))) ≫ ((U.v.app ⟨T'⟩).toFunctor.map ((R.v.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (g.φ.hom.app T x))))) ≫ (U.v.naturality f.toLoc).hom.toNatTrans.app ((R.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (g.φ.hom.app T x))))) = ((U.v.app ⟨T'⟩).toFunctor.mapIso (g.α T' (Q.V.obj.map f x))).hom ≫ ((R.v.vcomp U.v).app ⟨T'⟩).toFunctor.map φφ ≫ ((R.v.vcomp U.v).naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (g.φ.hom.app T x))) := by
    have hg1 : ((U.v.app ⟨T'⟩).toFunctor.mapIso (g.α T' (Q.V.obj.map f x))).hom = (U.v.app ⟨T'⟩).toFunctor.map (g.α T' (Q.V.obj.map f x)).hom := e2
    have hg2 : ((R.v.vcomp U.v).app ⟨T'⟩).toFunctor.map φφ = (U.v.app ⟨T'⟩).toFunctor.map ((R.v.app ⟨T'⟩).toFunctor.map φφ) := hmid0
    have hg3 : ((R.v.vcomp U.v).naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (g.φ.hom.app T x))) = (U.v.app ⟨T'⟩).toFunctor.map ((R.v.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (g.φ.hom.app T x)))) ≫ (U.v.naturality f.toLoc).hom.toNatTrans.app ((R.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (g.φ.hom.app T x)))) := hR
    rw [hg1, hg2, hg3]
    exact Category.assoc _ _ _
  exact step1.trans (step2.trans (step3.trans (step4.trans (step5.trans (step6.trans (step7.trans (step8.trans step9)))))))

end HodgeAtoms.Stack
