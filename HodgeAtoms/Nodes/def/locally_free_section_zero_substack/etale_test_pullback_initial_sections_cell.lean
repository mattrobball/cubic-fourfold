module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.etaleSiteHomToCoGroth
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_test_pullback_initial_sections_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_cover_descent

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A functor sends a morphism between equal objects with subsingleton hom-set to the
morphism of the equality of the images. -/
private theorem map_eq_eqToHom_of_subsingleton {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {a b : C} (hab : a = b) [Subsingleton (a ⟶ b)] (d : a ⟶ b) :
    F.map d = eqToHom (congrArg F.obj hab) := by
  subst hab
  rw [Subsingleton.elim d (𝟙 a), F.map_id, eqToHom_refl]

/-- For a pseudofunctor to categories, the identity comparison, the image of a morphism under
the identity, and the composition comparison with the identity on the right combine to the
morphism followed by the image of the right unitor. -/
private theorem mapId_inv_map_mapComp_id_inv {B : Type*} [Bicategory B]
    (F : Pseudofunctor B Cat) {a b : B} (f : a ⟶ b)
    {A : F.obj b} {x : F.obj a} (H : A ⟶ (F.map f).toFunctor.obj x) :
    (F.mapId b).inv.toNatTrans.app A ≫ (F.map (𝟙 b)).toFunctor.map H ≫
        (F.mapComp f (𝟙 b)).inv.toNatTrans.app x =
      H ≫ (F.map₂ (ρ_ f).inv).toNatTrans.app x := by
  have h1 := (F.mapId b).inv.toNatTrans.naturality H
  rw [← Category.assoc, ← h1, F.mapComp_id_right_inv_app]
  simp

/-- Cancelling a composition comparison against a primed composition comparison of an equal
first map. -/
private theorem mapComp_inv_mapComp'_hom_cancel {D : Type*} [Category D]
    (F : Pseudofunctor (LocallyDiscrete D) Cat) {a b c : LocallyDiscrete D}
    (f₁ f₂ : a ⟶ b) (g : b ⟶ c) (fg : a ⟶ c) (h : f₂ ≫ g = fg) (hf : f₁ = f₂) (x : F.obj a)
    (e₁ : (F.map g).toFunctor.obj ((F.map f₂).toFunctor.obj x) =
      (F.map g).toFunctor.obj ((F.map f₁).toFunctor.obj x))
    (e₂ : (F.map (f₁ ≫ g)).toFunctor.obj x = (F.map fg).toFunctor.obj x)
    {W : F.obj c} (t : (F.map g).toFunctor.obj ((F.map f₂).toFunctor.obj x) ⟶ W) :
    eqToHom e₁ ≫ (F.mapComp f₁ g).inv.toNatTrans.app x ≫ eqToHom e₂ ≫
        (F.mapComp' f₂ g fg h).hom.toNatTrans.app x ≫ t = t := by
  subst hf
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  simp

/-- The coherence of the fibre of a composite of test arrows whose first arrow has identity
base: the identity comparison, the images under the identity, the composition comparisons and
an inverse pair collapse to the image of the first fibre map. -/
private theorem cogroth_id_comp_fiber_coherence {D : Type*} [Category D]
    (F : Pseudofunctor (LocallyDiscrete D) Cat) {a b c : LocallyDiscrete D}
    (f : a ⟶ b) (g : b ⟶ c) (fg : a ⟶ c) (h : f ≫ g = fg)
    {x : F.obj a} {A A' : F.obj b} (H₁ : A ⟶ A')
    (H₂ : A' ⟶ (F.map f).toFunctor.obj x)
    (H₂' : (F.map f).toFunctor.obj x ⟶ A') (hH : H₂ ≫ H₂' = 𝟙 A')
    (e : (F.map ((f ≫ 𝟙 b) ≫ g)).toFunctor.obj x = (F.map fg).toFunctor.obj x)
    {W : F.obj c} (t : (F.map g).toFunctor.obj A' ⟶ W) :
    (F.map g).toFunctor.map ((F.mapId b).inv.toNatTrans.app A) ≫
      (F.map g).toFunctor.map ((F.map (𝟙 b)).toFunctor.map H₁) ≫
      (F.map g).toFunctor.map ((F.map (𝟙 b)).toFunctor.map H₂) ≫
      (F.map g).toFunctor.map ((F.mapComp f (𝟙 b)).inv.toNatTrans.app x) ≫
      (F.mapComp (f ≫ 𝟙 b) g).inv.toNatTrans.app x ≫ eqToHom e ≫
      (F.mapComp' f g fg h).hom.toNatTrans.app x ≫
      (F.map g).toFunctor.map H₂' ≫ t =
    (F.map g).toFunctor.map H₁ ≫ t := by
  have hC := mapId_inv_map_mapComp_id_inv F f (H₁ ≫ H₂)
  have key : (F.map g).toFunctor.map ((F.mapId b).inv.toNatTrans.app A) ≫
      (F.map g).toFunctor.map ((F.map (𝟙 b)).toFunctor.map H₁) ≫
      (F.map g).toFunctor.map ((F.map (𝟙 b)).toFunctor.map H₂) ≫
      (F.map g).toFunctor.map ((F.mapComp f (𝟙 b)).inv.toNatTrans.app x) =
      (F.map g).toFunctor.map ((H₁ ≫ H₂) ≫ (F.map₂ (ρ_ f).inv).toNatTrans.app x) := by
    rw [← hC]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [reassoc_of% key, PrelaxFunctor.map₂_eq_eqToHom, Cat.eqToHom_app]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc, eqToHom_map]
  rw [mapComp_inv_mapComp'_hom_cancel F (f ≫ 𝟙 b) f g fg h
    (LocallyDiscrete.eq_of_hom (ρ_ f).hom)]
  simp only [← CategoryTheory.Functor.map_comp_assoc, Category.assoc, hH, Category.comp_id]

/-- In a discrete category, the image of a morphism followed by the morphism of an equality is
the morphism of the composite equality. -/
private theorem map_discrete_comp_eqToHom {C D : Type*} [Category C] [IsDiscrete C] [Category D]
    (F : C ⥤ D) {a b : C} (m : a ⟶ b) {Y' : D} (h : F.obj b = Y') :
    F.map m ≫ eqToHom h = eqToHom ((congrArg F.obj (IsDiscrete.eq_of_hom m)).trans h) := by
  obtain rfl := IsDiscrete.eq_of_hom m
  rw [Subsingleton.elim m (𝟙 a), F.map_id, Category.id_comp]

/-- The inverse naturality of a chart map commutes with discrete arrows. -/
private theorem naturality_inv_map_discrete {V : AlgSpace.{u}} {C : SchPseudofunctor.{u}}
    (v : (ofAlgSpace V).toSchPseudofunctor ⟶ C) {Z Z' : Scheme.{u}ᵒᵖ} (u : Z ⟶ Z')
    {P Q : (ofAlgSpace V).toSchPseudofunctor.obj ⟨Z⟩} (m : P ⟶ Q) {R : C.obj ⟨Z'⟩}
    (t : (v.app ⟨Z'⟩).toFunctor.obj
      (((ofAlgSpace V).toSchPseudofunctor.map u.toLoc).toFunctor.obj Q) ⟶ R) :
    (C.map u.toLoc).toFunctor.map ((v.app ⟨Z⟩).toFunctor.map m) ≫
        (v.naturality u.toLoc).inv.toNatTrans.app Q ≫ t =
      (v.naturality u.toLoc).inv.toNatTrans.app P ≫
        (v.app ⟨Z'⟩).toFunctor.map
          (((ofAlgSpace V).toSchPseudofunctor.map u.toLoc).toFunctor.map m) ≫ t := by
  have hn := (v.naturality u.toLoc).inv.toNatTrans.naturality m
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ t) hn

variable {Y : StackInGroupoids.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- The cell identity behind the naturality of initial chart pairs: for a map of charts
`f : W ⟶ U`, a point `k` of `W`, a point `j` of `U` with an arrow `g : j ⟶ f(k)` of elements,
and a map `p` from a scheme `Z` to the scheme of `k`, the image under `p` of the fibre of the
test arrow attached to `f` and `g`, followed by the composition comparison and the inverse
naturality of `U` at the composite point map, is heterogeneously equal to the inverse
naturality of `W` at `p` followed by the pointwise isomorphism of `f`. -/
theorem etaleCoGroth_cell_core {W U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (f : W ⟶ U) (k : W.V.obj.Elements) (j : U.V.obj.Elements)
    (g : j ⟶ (NatTrans.mapElements f.φ.hom).obj k) {Z : Scheme.{u}}
    (p : Z ⟶ k.1.unop) (q : Z ⟶ j.1.unop) (hq : p ≫ g.1.unop = q)
    (e : (Y.toSchPseudofunctor.map
          ((etaleSiteHomToCoGroth f k ≫ etaleElemHomToCoGroth U g).base.op.toLoc ≫
            p.op.toLoc)).toFunctor.obj (etaleElemToCoGroth U j).fiber =
        (Y.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (etaleElemToCoGroth U j).fiber) :
    HEq ((Y.toSchPseudofunctor.map p.op.toLoc).toFunctor.map
          (etaleSiteHomToCoGroth f k ≫ etaleElemHomToCoGroth U g).fiber ≫
        (Y.toSchPseudofunctor.mapComp
          (etaleSiteHomToCoGroth f k ≫ etaleElemHomToCoGroth U g).base.op.toLoc
          p.op.toLoc).inv.toNatTrans.app (etaleElemToCoGroth U j).fiber ≫
        eqToHom e ≫
        (U.v.naturality q.op.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk j.2)))
      ((W.v.naturality p.op.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk k.2)) ≫
        (f.α (op Z) (W.V.obj.map p.op k.2)).hom) := by
  subst hq
  -- The target points agree.
  have hpt : U.V.obj.map (p ≫ g.1.unop).op j.2 = f.φ.hom.app (op Z) (W.V.obj.map p.op k.2) := by
    have hg : U.V.obj.map g.1 j.2 = f.φ.hom.app k.1 k.2 := g.2
    rw [op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]
    erw [hg]
    exact (NatTrans.naturality_apply f.φ.hom p.op k.2).symm
  have hTgt : (U.v.app ⟨op Z⟩).toFunctor.obj
        (ULift.up (Discrete.mk (U.V.obj.map (p ≫ g.1.unop).op j.2))) =
      (U.v.app ⟨op Z⟩).toFunctor.obj
        (ULift.up (Discrete.mk (f.φ.hom.app (op Z) (W.V.obj.map p.op k.2)))) :=
    congrArg (fun c => (U.v.app ⟨op Z⟩).toFunctor.obj (ULift.up (Discrete.mk c))) hpt
  refine (CategoryTheory.comp_eqToHom_heq _ hTgt).symm.trans (heq_of_eq ?_)
  -- The naturality of `f` at `p`, with the discrete arrow written as an equality.
  have hnat := f.α_naturality p.op k.2
  rw [map_eq_eqToHom_of_subsingleton (U.v.app ⟨op Z⟩).toFunctor
    (congrArg (fun c => ULift.up.{u + 1} (Discrete.mk c))
      (NatTrans.naturality_apply f.φ.hom p.op k.2))] at hnat
  -- The inverse naturality of `U` at the composite point map.
  have hcomp := Pseudofunctor.StrongTrans.naturality_comp'_inv_app U.v g.1.unop.op.toLoc
    p.op.toLoc (p ≫ g.1.unop).op.toLoc (by rw [op_comp, Quiver.Hom.comp_toLoc])
    (ULift.up (Discrete.mk j.2))
  simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
    Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, etaleSiteHomToCoGroth,
    etaleElemHomToCoGroth, Pseudofunctor.CoGrothendieck.map_map_fiber,
    Pseudofunctor.CoGrothendieck.map_map_base]
  rw [hcomp]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  erw [cogroth_id_comp_fiber_coherence Y.toSchPseudofunctor g.hom.unop.op.toLoc p.op.toLoc
    (p ≫ g.hom.unop).op.toLoc _ (hH := Cat.Hom.hom_inv_id_toNatTrans_app
      (U.v.naturality g.hom.unop.op.toLoc) (ULift.up (Discrete.mk j.2)))]
  erw [naturality_inv_map_discrete U.v p.op]
  rw [← (U.v.app ⟨op Z⟩).toFunctor.map_comp_assoc, map_discrete_comp_eqToHom]
  -- The right-hand side, from the naturality of `f` at `p`.
  have E : f.φ.hom.app (op Z) (W.V.obj.map p.op k.2) = U.V.obj.map p.op (f.φ.hom.app k.1 k.2) :=
    NatTrans.naturality_apply f.φ.hom p.op k.2
  have hnat' : (W.v.naturality p.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk k.2)) ≫
      (Y.toSchPseudofunctor.map p.op.toLoc).toFunctor.map (f.α k.1 k.2).hom =
      (f.α (op Z) (W.V.obj.map p.op k.2)).hom ≫
        eqToHom (congrArg (fun c => (U.v.app ⟨op Z⟩).toFunctor.obj (ULift.up (Discrete.mk c))) E) ≫
        (U.v.naturality p.op.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk (f.φ.hom.app k.1 k.2))) := hnat
  have hR : (W.v.naturality p.op.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk k.2)) ≫
      (f.α (op Z) (W.V.obj.map p.op k.2)).hom =
      (Y.toSchPseudofunctor.map p.op.toLoc).toFunctor.map (f.α k.1 k.2).hom ≫
        (U.v.naturality p.op.toLoc).inv.toNatTrans.app
          (ULift.up (Discrete.mk (f.φ.hom.app k.1 k.2))) ≫
        eqToHom (congrArg (fun c => (U.v.app ⟨op Z⟩).toFunctor.obj (ULift.up (Discrete.mk c)))
          E.symm) := by
    calc (W.v.naturality p.op.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk k.2)) ≫
          (f.α (op Z) (W.V.obj.map p.op k.2)).hom =
        (W.v.naturality p.op.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk k.2)) ≫
          ((f.α (op Z) (W.V.obj.map p.op k.2)).hom ≫
            eqToHom (congrArg (fun c => (U.v.app ⟨op Z⟩).toFunctor.obj
              (ULift.up (Discrete.mk c))) E) ≫
            (U.v.naturality p.op.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk (f.φ.hom.app k.1 k.2)))) ≫
          (U.v.naturality p.op.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk (f.φ.hom.app k.1 k.2))) ≫
          eqToHom (congrArg (fun c => (U.v.app ⟨op Z⟩).toFunctor.obj
            (ULift.up (Discrete.mk c))) E.symm) := by
          simp
      _ = (W.v.naturality p.op.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk k.2)) ≫
          ((W.v.naturality p.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk k.2)) ≫
            (Y.toSchPseudofunctor.map p.op.toLoc).toFunctor.map (f.α k.1 k.2).hom) ≫
          (U.v.naturality p.op.toLoc).inv.toNatTrans.app
            (ULift.up (Discrete.mk (f.φ.hom.app k.1 k.2))) ≫
          eqToHom (congrArg (fun c => (U.v.app ⟨op Z⟩).toFunctor.obj
            (ULift.up (Discrete.mk c))) E.symm) := by
          rw [hnat']
      _ = _ := by simp
  rw [hR]
  rfl

/-- The forward map of an isomorphism heterogeneously equal to another one is the other's
forward map conjugated by the equalities of the endpoints. -/
private theorem iso_hom_eq_of_heq {C : Type*} [Category C] {P Q P' Q' : C} (i : P ≅ Q)
    (i' : P' ≅ Q') (hP : P = P') (hQ : Q = Q') (h : HEq i i') :
    i.hom = eqToHom hP ≫ i'.hom ≫ eqToHom hQ.symm := by
  subst hP
  subst hQ
  cases h
  simp

/-- Points moved by heterogeneously equal maps of algebraic spaces agree after transport. -/
theorem φ_cast_eq {V₁ V₁' V₂ V₂' : AlgSpace.{u}} (h₁ : V₁' = V₁) (h₂ : V₂' = V₂)
    {φ' : V₁' ⟶ V₂'} {φ : V₁ ⟶ V₂} (hφ : HEq φ' φ) (T : Scheme.{u}ᵒᵖ) (x : V₁'.obj.obj T) :
    (eqToHom h₂).hom.app T (φ'.hom.app T x) = φ.hom.app T ((eqToHom h₁).hom.app T x) := by
  subst h₁
  subst h₂
  cases hφ
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- For postcomposition along a representable map out of a stack with discrete fibres, the
pointwise isomorphism of the image of a map, followed by any morphism, is heterogeneously
equal to that morphism. -/
private theorem etalePostcomp_map_α_hom_comp_heq {X Y' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y' X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    [hdisc : ∀ T : Scheme.{u}ᵒᵖ, IsDiscrete (Y'.toSchPseudofunctor.obj ⟨T⟩)]
    {W₁ W₂ : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor} (f : W₁ ⟶ W₂)
    (T : Scheme.{u}ᵒᵖ) (x : ((etalePostcompFunctor g hg).obj W₁).V.obj.obj T)
    {R : X.toSchPseudofunctor.obj ⟨T⟩}
    (m : (((etalePostcompFunctor g hg).obj W₂).v.app ⟨T⟩).toFunctor.obj
      (ULift.up (Discrete.mk
        ((EtaleSiteHom.φ ((etalePostcompFunctor g hg).map f)).hom.app T x))) ⟶ R) :
    HEq ((EtaleSiteHom.α ((etalePostcompFunctor g hg).map f) T x).hom ≫ m) m := by
  have h₁ := etalePostcompFunctor_obj_underlying g hg W₁
  have h₂ := etalePostcompFunctor_obj_underlying g hg W₂
  have hP := chart_obj_eq_of_heq h₁ (etalePostcompFunctor_obj_chartMap g hg W₁) T x
  have hpt := φ_cast_eq h₁ h₂ (etalePostcompFunctor_map_φ g hg f) T x
  have hQ := (chart_obj_eq_of_heq h₂ (etalePostcompFunctor_obj_chartMap g hg W₂) T _).trans
    (congrArg (fun c => ((W₂.v.vcomp g).app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk c))) hpt)
  have hiso := iso_hom_eq_of_heq _ _ hP hQ (etalePostcompFunctor_map_α_heq g hg f T x)
  rw [hiso, Functor.mapIso_hom,
    Subsingleton.elim (f.α T ((eqToHom h₁).hom.app T x)).hom
      (eqToHom (IsDiscrete.eq_of_hom (f.α T ((eqToHom h₁).hom.app T x)).hom)),
    eqToHom_map]
  simp only [eqToHom_trans, Category.assoc, eqToHom_trans_assoc]
  exact CategoryTheory.eqToHom_comp_heq m _

set_option backward.isDefEq.respectTransparency false in
/-- The pointwise isomorphism of the chart isomorphism at an initial element `j`, at a point
`x`, is heterogeneously equal to the inverse naturality isomorphism of the chart map of `U` at
the map from the scheme of `x` to the scheme of `j` given by `x`, evaluated at `j`. -/
theorem initialChartIso_hom_α_hom_heq (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (j : U.V.obj.Elements) (i : IsInitial j) (Z : Scheme.{u}ᵒᵖ)
    (x : ((etalePostcompFunctor (projectiveBundlePoint (etaleElemToCoGroth U j))
      (initialPoint_etale U j i)).obj
      ((zariskiRestrictionSiteFunctor
        (schemeStack (etaleElemToCoGroth U j).base).toSchPseudofunctor
        (etaleElemToCoGroth U j).base
        (((schemeEtaleComparisonFunctor (etaleElemToCoGroth U j).base).obj
          (Scheme.Etale.mk (𝟙 (etaleElemToCoGroth U j).base))).object).v
        (((schemeEtaleComparisonFunctor (etaleElemToCoGroth U j).base).obj
          (Scheme.Etale.mk (𝟙 (etaleElemToCoGroth U j).base))).object).isEtale).obj
        ⊤)).V.obj.obj Z) :
    HEq (EtaleSiteHom.α (initialChartIso U j i).hom Z x).hom
      ((U.v.naturality ((show Z.unop ⟶ (⊤ : ((etaleElemToCoGroth U j).base).Opens).toScheme from
          (eqToHom (etalePostcompFunctor_obj_underlying
            (projectiveBundlePoint (etaleElemToCoGroth U j)) (initialPoint_etale U j i)
            (schemeEtaleObj (etaleElemToCoGroth U j).base
              (⊤ : ((etaleElemToCoGroth U j).base).Opens).ι))).hom.app Z
            ((EtaleSiteHom.φ ((etalePostcompFunctor (projectiveBundlePoint (etaleElemToCoGroth U j))
              (initialPoint_etale U j i)).map
                (zariskiIsoG (etaleElemToCoGroth U j).base ⊤).inv)).hom.app Z x)) ≫
          (⊤ : ((etaleElemToCoGroth U j).base).Opens).ι).op.toLoc).inv.toNatTrans.app
        (ULift.up (Discrete.mk j.2))) := by
  haveI : ∀ W : Scheme.{u}ᵒᵖ,
      IsDiscrete ((schemeStack (etaleElemToCoGroth U j).base).toSchPseudofunctor.obj ⟨W⟩) :=
    fun W => inferInstanceAs (IsDiscrete ((Pseudofunctor.ofPresheaf.{u + 1}
      (yoneda.obj (etaleElemToCoGroth U j).base)).obj ⟨W⟩))
  rw [initialChartIso_hom, EtaleSiteHom.comp_α_hom]
  exact (etalePostcomp_map_α_hom_comp_heq _ _ _ _ _ _).trans
    (initialChartHom_α_hom_heq U j i Z _)

end HodgeAtoms.Stack
