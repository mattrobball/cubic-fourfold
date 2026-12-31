module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composition_inverse_image_compatibility.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_postcomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_morphism.api

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u w

set_option quotPrecheck false in
local notation "Site(" X ")" => AlgebraicSpaceEtaleObject (X).toSchPseudofunctor
set_option quotPrecheck false in
local notation "J(" X ")" => etaleTopology (X).toSchPseudofunctor

/-- The section of a direct image that corresponds to a morphism out of the inverse image of a
sheafified representable is its composite with the map from section pairs. -/
private theorem inducedEtale_homEquiv_eq {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X)
    {G : Sheaf J(X) (Type (u + 1))} (V : Site(Y))
    (w : (inducedEtaleRingedToposMorphism φ hY hX).geometric.L.obj
      ((presheafToSheaf J(Y) (Type (u + 1))).obj (yoneda.obj V)) ⟶ G) :
    yonedaEquiv (sheafificationAdjunction J(Y) (Type (u + 1)) |>.homEquiv _ _
        ((inducedEtaleRingedToposMorphism φ hY hX).geometric.adj.homEquiv _ _ w)) =
      (show (sectionPairFunctor φ hY hX).obj V ⟶ G from
        sectionPairsToEtaleInverseImage hY hX φ V ≫ w) := by
  obtain ⟨ι, hι, hι'⟩ := exists_sheafifiedRepresentableIso_inducedEtale φ hY hX
  let g := (inducedEtaleRingedToposMorphism φ hY hX).geometric
  let c := g.adj.homEquiv _ _ w
  let x : (sectionPairFunctor φ hY hX).obj V ⟶ G :=
    yonedaEquiv (sheafificationAdjunction J(Y) (Type (u + 1)) |>.homEquiv _ _ c)
  change x = sectionPairsToEtaleInverseImage hY hX φ V ≫ w
  have he : sectionPairsToEtaleInverseImage hY hX φ V = ι.inv.app V := by
    rw [sectionPairsToEtaleInverseImage_eq]
    exact (hι' V).symm
  rw [he]
  apply ObjectProperty.hom_ext
  ext W sp
  have h := hι V x (op W.unop).unop sp
  have hc : ((sheafificationAdjunction J(Y) (Type (u + 1))).homEquiv _ _).symm
      (yonedaEquiv.symm (show ((sheafToPresheaf J(Y) (Type (u + 1))).obj (g.R.obj G)).obj (op V) from x)) = c := by
    dsimp only [x]
    exact (congrArg _ (Equiv.symm_apply_apply _ _)).trans (Equiv.symm_apply_apply _ _)
  have hw : (g.adj.homEquiv _ _).symm c = w := Equiv.symm_apply_apply _ _
  unfold evaluateDirectImageSection at h
  change (((g.adj.homEquiv _ _).symm
      (((sheafificationAdjunction J(Y) (Type (u + 1))).homEquiv _ _).symm
        (yonedaEquiv.symm (show ((sheafToPresheaf J(Y) (Type (u + 1))).obj (g.R.obj G)).obj (op V) from x)))).hom.app W
          ((ι.inv.app V).hom.app W sp)) = x.hom.app W sp at h
  rw [hc, hw] at h
  exact h.symm

/-- For a comparison `a` of the inverse image of a geometric morphism with a composite of inverse
images, the direct-image comparison sends the section corresponding to a morphism `w` out of an
inverse image to the section corresponding to the transpose of `a⁻¹` followed by `w`. -/
private theorem geometricIsoFromInverseImage_beta_section
    {C D B : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    (p : GeometricMorphism J H) (pf : GeometricMorphism J K) (pg : GeometricMorphism K H)
    (a : p.L ≅ (GeometricMorphism.comp pf pg).L) (F : Sheaf H (Type w)) (V : C)
    (xh : p.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V)) ⟶ F) :
    ((Sheaf.RingedToposMorphism.geometricIsoFromInverseImage a).beta.hom.app F).hom.app (op V)
        (yonedaEquiv (sheafificationAdjunction J (Type w) |>.homEquiv _ _
          (p.adj.homEquiv _ _ xh))) =
      yonedaEquiv (sheafificationAdjunction J (Type w) |>.homEquiv _ _
        (pf.adj.homEquiv _ _ (pg.adj.homEquiv _ _
          (a.inv.app ((presheafToSheaf J (Type w)).obj (yoneda.obj V)) ≫ xh)))) := by
  have hbeta : (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage a).beta.hom =
      conjugateEquiv p.adj (pf.adj.comp pg.adj) a.inv := by
    refine (congrArg Iso.hom
      (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections a).2).trans ?_
    rfl
  have key : ∀ {A : Sheaf J (Type w)} (v : p.L.obj A ⟶ F),
      p.adj.homEquiv _ _ v ≫ (conjugateEquiv p.adj (pf.adj.comp pg.adj) a.inv).app F =
        pf.adj.homEquiv _ _ (pg.adj.homEquiv _ _ (a.inv.app A ≫ v)) := by
    intro A v
    have h1 := unit_conjugateEquiv p.adj (pf.adj.comp pg.adj) a.inv A
    have h2 : (pf.adj.comp pg.adj).homEquiv A F (a.inv.app A ≫ v) =
        pf.adj.homEquiv _ _ (pg.adj.homEquiv _ _ (a.inv.app A ≫ v)) := by
      rw [Adjunction.comp_homEquiv]
      rfl
    refine Eq.trans ?_ h2
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc,
      (conjugateEquiv p.adj (pf.adj.comp pg.adj) a.inv).naturality v, ← Category.assoc, h1]
    exact (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((pg.R ⋙ pf.R).map_comp _ _).symm)
  rw [hbeta, ← key, (sheafificationAdjunction J (Type w)).homEquiv_naturality_right,
    yonedaEquiv_comp]
  rfl

/-- The direct-image form of the composition comparison of induced étale topos morphisms,
evaluated on section pairs, is evaluation at the pasted section pair. -/
theorem etaleRingedToposCompositionIso_beta_apply
    {X Y Z : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (F : Sheaf J(Z) (Type (u + 1))) (V : Site(X))
    (x : (sectionPairFunctor (g.vcomp f) hX hZ).obj V ⟶ F)
    (U : Site(Y)) (s : (sectionPairPresheaf f V hX hY).obj (op U))
    (W : Site(Z)) (t : (sectionPairPresheaf g U hY hZ).obj (op W)) :
    (show (sectionPairFunctor g hY hZ).obj U ⟶ F from
      (show (sectionPairFunctor f hX hY).obj V ⟶
          (inducedEtaleRingedToposMorphism g hY hZ).geometric.R.obj F from
        (((etaleRingedToposCompositionIso f g hX hY hZ).toGeometricIso.beta.hom.app F).hom.app
          (op V) x)).hom.app (op U) s).hom.app (op W) t =
      x.hom.app (op W) (etaleCompositeSectionPair f g hX hY hZ V U W s t) := by
  have eval : ∀ {T : Sheaf J(Z) (Type (u + 1))} (k : T ⟶ F) (τ : T.obj.obj (op W)),
      yonedaEquiv ((sheafificationAdjunction J(Z) (Type (u + 1))).homEquiv _ _
        (((sheafificationAdjunction J(Z) (Type (u + 1))).homEquiv _ _).symm
          (yonedaEquiv.symm τ) ≫ k)) = k.hom.app (op W) τ := by
    intro T k τ
    rw [(sheafificationAdjunction J(Z) (Type (u + 1))).homEquiv_naturality_right,
      yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  obtain ⟨xh, hx⟩ : ∃ xh : (inducedEtaleRingedToposMorphism (g.vcomp f) hX hZ).geometric.L.obj
      ((presheafToSheaf J(X) (Type (u + 1))).obj (yoneda.obj V)) ⟶ F,
      sectionPairsToEtaleInverseImage hX hZ (g.vcomp f) V ≫ xh = x := by
    let c := ((sheafificationAdjunction J(X) (Type (u + 1))).homEquiv (yoneda.obj V)
      ((inducedEtaleRingedToposMorphism (g.vcomp f) hX hZ).geometric.R.obj F)).symm
        (yonedaEquiv.symm (show ((sheafToPresheaf J(X) (Type (u + 1))).obj
          ((inducedEtaleRingedToposMorphism (g.vcomp f) hX hZ).geometric.R.obj F)).obj (op V)
          from x))
    refine ⟨((inducedEtaleRingedToposMorphism (g.vcomp f) hX hZ).geometric.adj.homEquiv _ _).symm c,
      (inducedEtale_homEquiv_eq (g.vcomp f) hX hZ V _).symm.trans ?_⟩
    rw [Equiv.apply_symm_apply]
    dsimp only [c]
    rw [Equiv.apply_symm_apply]
    exact yonedaEquiv.apply_symm_apply _
  subst x
  have hbx : (show (sectionPairFunctor f hX hY).obj V ⟶
        (inducedEtaleRingedToposMorphism g hY hZ).geometric.R.obj F from
      (((etaleRingedToposCompositionIso f g hX hY hZ).toGeometricIso.beta.hom.app F).hom.app
        (op V) (show (sectionPairFunctor (g.vcomp f) hX hZ).obj V ⟶ F from
          sectionPairsToEtaleInverseImage hX hZ (g.vcomp f) V ≫ xh))) =
      sectionPairsToEtaleInverseImage hX hY f V ≫
        (inducedEtaleRingedToposMorphism g hY hZ).geometric.adj.homEquiv _ _
          ((etaleCompositionGeometricInverseImageIso f g hX hY hZ).inv.app
            ((presheafToSheaf J(X) (Type (u + 1))).obj (yoneda.obj V)) ≫ xh) := by
    rw [← inducedEtale_homEquiv_eq (g.vcomp f) hX hZ V xh,
      etaleRingedToposCompositionIso_toGeometricIso]
    refine Eq.trans ?_ (inducedEtale_homEquiv_eq f hX hY V _)
    exact geometricIsoFromInverseImage_beta_section
      (inducedEtaleRingedToposMorphism (g.vcomp f) hX hZ).geometric
      (inducedEtaleRingedToposMorphism f hX hY).geometric
      (inducedEtaleRingedToposMorphism g hY hZ).geometric
      (etaleCompositionGeometricInverseImageIso f g hX hY hZ) F V xh
  rw [hbx]
  have hs : (show (sectionPairFunctor g hY hZ).obj U ⟶ F from
      (sectionPairsToEtaleInverseImage hX hY f V ≫
        (inducedEtaleRingedToposMorphism g hY hZ).geometric.adj.homEquiv _ _
          ((etaleCompositionGeometricInverseImageIso f g hX hY hZ).inv.app
            ((presheafToSheaf J(X) (Type (u + 1))).obj (yoneda.obj V)) ≫ xh)).hom.app (op U) s) =
      sectionPairsToEtaleInverseImage hY hZ g U ≫
        (inducedEtaleRingedToposMorphism g hY hZ).geometric.L.map
          (((sheafificationAdjunction J(Y) (Type (u + 1))).homEquiv _ _).symm
              (yonedaEquiv.symm (show ((sheafToPresheaf J(Y) (Type (u + 1))).obj
                ((sectionPairFunctor f hX hY).obj V)).obj (op U) from s)) ≫
              sectionPairsToEtaleInverseImage hX hY f V) ≫
          (etaleCompositionGeometricInverseImageIso f g hX hY hZ).inv.app
            ((presheafToSheaf J(X) (Type (u + 1))).obj (yoneda.obj V)) ≫ xh := by
    refine Eq.trans ?_ (inducedEtale_homEquiv_eq g hY hZ U _)
    rw [Adjunction.homEquiv_naturality_left, Category.assoc,
      (sheafificationAdjunction J(Y) (Type (u + 1))).homEquiv_naturality_right,
      yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  rw [hs]
  have hinv := etaleCompositionGeometricInverseImageIso_inv_sections f g hX hY hZ V U W s t
  have hd := congrArg (· ≫ xh) hinv
  simp only [Category.assoc] at hd
  refine (eval (T := (sectionPairFunctor g hY hZ).obj U) (_ ≫ _)
    (show ((sectionPairFunctor g hY hZ).obj U).obj.obj (op W) from t)).symm.trans ?_
  refine Eq.trans ?_ (eval (T := (sectionPairFunctor (g.vcomp f) hX hZ).obj V) _
    (show ((sectionPairFunctor (g.vcomp f) hX hZ).obj V).obj.obj (op W) from
      etaleCompositeSectionPair f g hX hY hZ V U W s t))
  exact congrArg (fun k => yonedaEquiv
    ((sheafificationAdjunction J(Z) (Type (u + 1))).homEquiv _ _ k)) hd

/-- Two section pairs for equal morphisms agree when their space maps agree and their 2-cells
agree at every point. -/
private theorem sectionPair_heq {X Y : StackInGroupoids.{u}} {k k' : StackInGroupoids.Hom Y X}
    (e : k = k') (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (V : Site(X)) (W : Site(Y))
    (τ : (sectionPairPresheaf k V hX hY).obj (op W))
    (τ' : (sectionPairPresheaf k' V hX hY).obj (op W))
    (h₁ : τ.1 = τ'.1)
    (h₂ : ∀ T x, HEq ((τ.2.hom.as.app T).toNatTrans.app x) ((τ'.2.hom.as.app T).toNatTrans.app x)) :
    HEq τ τ' := by
  subst e
  obtain ⟨φ, η⟩ := τ
  obtain ⟨φ', η'⟩ := τ'
  change φ = φ' at h₁
  subst h₁
  refine heq_of_eq (Sigma.ext rfl (heq_of_eq ?_))
  ext T x
  exact eq_of_heq (h₂ T x)

/-- Pasting section pairs is associative. -/
private theorem etaleCompositeSectionPair_assoc {A B C D : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom B A) (g : StackInGroupoids.Hom C B) (h : StackInGroupoids.Hom D C)
    (e : (h.vcomp g).vcomp f = h.vcomp (g.vcomp f))
    (hA : IsDeligneMumford A) (hB : IsDeligneMumford B) (hC : IsDeligneMumford C)
    (hD : IsDeligneMumford D) (V : Site(A)) (U : Site(B)) (W : Site(C)) (Q : Site(D))
    (s : (sectionPairPresheaf f V hA hB).obj (op U))
    (t : (sectionPairPresheaf g U hB hC).obj (op W))
    (r : (sectionPairPresheaf h W hC hD).obj (op Q)) :
    HEq (etaleCompositeSectionPair f (h.vcomp g) hA hB hD V U Q s
        (etaleCompositeSectionPair g h hB hC hD U W Q t r))
      (etaleCompositeSectionPair (g.vcomp f) h hA hC hD V W Q
        (etaleCompositeSectionPair f g hA hB hC V U W s t) r) := by
  refine sectionPair_heq e hA hD V Q _ _ (Category.assoc r.1 t.1 s.1) (fun S x => heq_of_eq ?_)
  refine (etaleCompositeSectionPair_snd_app f (h.vcomp g) hA hB hD V U Q s
    (etaleCompositeSectionPair g h hB hC hD U W Q t r) S x).trans ?_
  refine Eq.trans ?_ (etaleCompositeSectionPair_snd_app (g.vcomp f) h hA hC hD V W Q
    (etaleCompositeSectionPair f g hA hB hC V U W s t) r S x).symm
  refine Eq.trans ?_ (congrArg (· ≫ _) (etaleCompositeSectionPair_snd_app f g hA hB hC V U W s t S
    (ULift.up (Discrete.mk (r.1.hom.app S.as x.down.as))))).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  refine (congrArg (f.app S).toFunctor.map
    (etaleCompositeSectionPair_snd_app g h hB hC hD U W Q t r S x)).trans ?_
  exact (f.app S).toFunctor.map_comp _ _

/-- Evaluating the composite comparison that first splits off the last two morphisms. -/
private theorem etaleRingedToposCompositionIso_beta_left {A B C D : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom B A) (g : StackInGroupoids.Hom C B) (h : StackInGroupoids.Hom D C)
    (hA : IsDeligneMumford A) (hB : IsDeligneMumford B) (hC : IsDeligneMumford C)
    (hD : IsDeligneMumford D) (F : Sheaf J(D) (Type (u + 1))) (V : Site(A))
    (x : (sectionPairFunctor ((h.vcomp g).vcomp f) hA hD).obj V ⟶ F)
    (y : (sectionPairFunctor f hA hB).obj V ⟶
      (inducedEtaleRingedToposMorphism (h.vcomp g) hB hD).geometric.R.obj F)
    (hy : y = ((etaleRingedToposCompositionIso f (h.vcomp g) hA hB hD).toGeometricIso.beta.hom.app
      F).hom.app (op V) x)
    (U : Site(B)) (s : (sectionPairPresheaf f V hA hB).obj (op U))
    (W : Site(C)) (t : (sectionPairPresheaf g U hB hC).obj (op W))
    (Q : Site(D)) (r : (sectionPairPresheaf h W hC hD).obj (op Q)) :
    (show (sectionPairFunctor h hC hD).obj W ⟶ F from
      (show (sectionPairFunctor g hB hC).obj U ⟶
          (inducedEtaleRingedToposMorphism h hC hD).geometric.R.obj F from
        (((etaleRingedToposCompositionIso g h hB hC hD).toGeometricIso.beta.hom.app F).hom.app
          (op U) (show ((inducedEtaleRingedToposMorphism (h.vcomp g) hB hD).geometric.R.obj
            F).obj.obj (op U) from y.hom.app (op U) s))).hom.app (op W) t).hom.app (op Q) r =
      x.hom.app (op Q) (etaleCompositeSectionPair f (h.vcomp g) hA hB hD V U Q s
        (etaleCompositeSectionPair g h hB hC hD U W Q t r)) := by
  refine (etaleRingedToposCompositionIso_beta_apply g h hB hC hD F U (y.hom.app (op U) s)
    W t Q r).trans ?_
  subst hy
  exact etaleRingedToposCompositionIso_beta_apply f (h.vcomp g) hA hB hD F V x U s Q
    (etaleCompositeSectionPair g h hB hC hD U W Q t r)

/-- Evaluating the composite comparison that first splits off the first two morphisms. -/
private theorem etaleRingedToposCompositionIso_beta_right {A B C D : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom B A) (g : StackInGroupoids.Hom C B) (h : StackInGroupoids.Hom D C)
    (hA : IsDeligneMumford A) (hB : IsDeligneMumford B) (hC : IsDeligneMumford C)
    (hD : IsDeligneMumford D) (F : Sheaf J(D) (Type (u + 1))) (V : Site(A))
    (x : (sectionPairFunctor (h.vcomp (g.vcomp f)) hA hD).obj V ⟶ F)
    (y : (sectionPairFunctor (g.vcomp f) hA hC).obj V ⟶
      (inducedEtaleRingedToposMorphism h hC hD).geometric.R.obj F)
    (hy : y = ((etaleRingedToposCompositionIso (g.vcomp f) h hA hC
      hD).toGeometricIso.beta.hom.app F).hom.app (op V) x)
    (U : Site(B)) (s : (sectionPairPresheaf f V hA hB).obj (op U))
    (W : Site(C)) (t : (sectionPairPresheaf g U hB hC).obj (op W))
    (Q : Site(D)) (r : (sectionPairPresheaf h W hC hD).obj (op Q)) :
    (show (sectionPairFunctor h hC hD).obj W ⟶ F from
      (show (sectionPairFunctor g hB hC).obj U ⟶
          (inducedEtaleRingedToposMorphism h hC hD).geometric.R.obj F from
        (show (sectionPairFunctor f hA hB).obj V ⟶
            (inducedEtaleRingedToposMorphism g hB hC).geometric.R.obj
              ((inducedEtaleRingedToposMorphism h hC hD).geometric.R.obj F) from
          ((etaleRingedToposCompositionIso f g hA hB hC).toGeometricIso.beta.hom.app
            ((inducedEtaleRingedToposMorphism h hC hD).geometric.R.obj F)).hom.app (op V) y).hom.app
            (op U) s).hom.app (op W) t).hom.app (op Q) r =
      x.hom.app (op Q) (etaleCompositeSectionPair (g.vcomp f) h hA hC hD V W Q
        (etaleCompositeSectionPair f g hA hB hC V U W s t) r) := by
  refine (congrArg (fun m => (show (sectionPairFunctor h hC hD).obj W ⟶ F from m).hom.app (op Q) r)
    (etaleRingedToposCompositionIso_beta_apply f g hA hB hC
      ((inducedEtaleRingedToposMorphism h hC hD).geometric.R.obj F) V y U s W t)).trans ?_
  subst hy
  exact etaleRingedToposCompositionIso_beta_apply (g.vcomp f) h hA hC hD F V x W
    (etaleCompositeSectionPair f g hA hB hC V U W s t) Q r

/-- Transport of a direct-image section along an equality of morphisms of stacks. -/
private theorem eqToHom_directImage_apply {A D : StackInGroupoids.{u}}
    (k k' : StackInGroupoids.Hom D A) (e : k = k') (hA : IsDeligneMumford A)
    (hD : IsDeligneMumford D) (F : Sheaf J(D) (Type (u + 1))) (V : Site(A)) (Q : Site(D))
    (x : (sectionPairFunctor k hA hD).obj V ⟶ F)
    (τ : (sectionPairPresheaf k V hA hD).obj (op Q))
    (τ' : (sectionPairPresheaf k' V hA hD).obj (op Q)) (hτ : HEq τ τ') :
    (show (sectionPairFunctor k' hA hD).obj V ⟶ F from
      ((eqToHom (congrArg
        (fun k => (inducedEtaleRingedToposMorphism k hA hD).geometric.R.obj F) e)).hom.app
          (op V)) x).hom.app (op Q) τ' = x.hom.app (op Q) τ := by
  subst e
  cases eq_of_heq hτ
  rfl

/-- Associativity of the direct-image composition comparisons, for any map `ε` that moves
direct-image sections along the reassociation of the three morphisms. -/
private theorem etaleRingedToposCompositionIso_beta_assoc_aux {A B C D : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom B A) (g : StackInGroupoids.Hom C B) (h : StackInGroupoids.Hom D C)
    (e : (h.vcomp g).vcomp f = h.vcomp (g.vcomp f))
    (hA : IsDeligneMumford A) (hB : IsDeligneMumford B) (hC : IsDeligneMumford C)
    (hD : IsDeligneMumford D) (F : Sheaf J(D) (Type (u + 1)))
    (ε : (inducedEtaleRingedToposMorphism ((h.vcomp g).vcomp f) hA hD).geometric.R.obj F ⟶
      (inducedEtaleRingedToposMorphism (h.vcomp (g.vcomp f)) hA hD).geometric.R.obj F)
    (hε : ∀ (V : Site(A)) (Q : Site(D))
      (x : (sectionPairFunctor ((h.vcomp g).vcomp f) hA hD).obj V ⟶ F)
      (τ : (sectionPairPresheaf ((h.vcomp g).vcomp f) V hA hD).obj (op Q))
      (τ' : (sectionPairPresheaf (h.vcomp (g.vcomp f)) V hA hD).obj (op Q)), HEq τ τ' →
      (show (sectionPairFunctor (h.vcomp (g.vcomp f)) hA hD).obj V ⟶ F from
        (ε.hom.app (op V)) x).hom.app (op Q) τ' = x.hom.app (op Q) τ) :
    (etaleRingedToposCompositionIso f (h.vcomp g) hA hB hD).toGeometricIso.beta.hom.app F ≫
        (inducedEtaleRingedToposMorphism f hA hB).geometric.R.map
          ((etaleRingedToposCompositionIso g h hB hC hD).toGeometricIso.beta.hom.app F) =
      ε ≫
        (etaleRingedToposCompositionIso (g.vcomp f) h hA hC hD).toGeometricIso.beta.hom.app F ≫
        (etaleRingedToposCompositionIso f g hA hB hC).toGeometricIso.beta.hom.app
          ((inducedEtaleRingedToposMorphism h hC hD).geometric.R.obj F) := by
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun V => ?_)
  refine ConcreteCategory.hom_ext _ _ (fun x => ?_)
  refine (inducedEtaleGeometricMorphism_R_map_app f hA hB
    ((etaleRingedToposCompositionIso g h hB hC hD).toGeometricIso.beta.hom.app F) V.unop
    (((etaleRingedToposCompositionIso f (h.vcomp g) hA hB hD).toGeometricIso.beta.hom.app F).hom.app
      V x)).trans ?_
  apply ObjectProperty.hom_ext
  ext U s
  apply ObjectProperty.hom_ext
  ext W t
  apply ObjectProperty.hom_ext
  ext Q r
  refine (etaleRingedToposCompositionIso_beta_left f g h hA hB hC hD F V.unop x _ rfl U.unop s
    W.unop t Q.unop r).trans ?_
  refine Eq.symm ((etaleRingedToposCompositionIso_beta_right f g h hA hB hC hD F V.unop _ _ rfl
    U.unop s W.unop t Q.unop r).trans ?_)
  exact hε V.unop Q.unop x _ _
    (etaleCompositeSectionPair_assoc f g h e hA hB hC hD V.unop U.unop W.unop Q.unop s t r)

/-- The direct-image composition comparisons of induced étale topos morphisms are associative. -/
theorem etaleRingedToposCompositionIso_beta_assoc {A B C D : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom B A) (g : StackInGroupoids.Hom C B) (h : StackInGroupoids.Hom D C)
    (e : (h.vcomp g).vcomp f = h.vcomp (g.vcomp f))
    (hA : IsDeligneMumford A) (hB : IsDeligneMumford B) (hC : IsDeligneMumford C)
    (hD : IsDeligneMumford D) (F : Sheaf J(D) (Type (u + 1))) :
    (etaleRingedToposCompositionIso f (h.vcomp g) hA hB hD).toGeometricIso.beta.hom.app F ≫
        (inducedEtaleRingedToposMorphism f hA hB).geometric.R.map
          ((etaleRingedToposCompositionIso g h hB hC hD).toGeometricIso.beta.hom.app F) =
      eqToHom (congrArg
          (fun k => (inducedEtaleRingedToposMorphism k hA hD).geometric.R.obj F) e) ≫
        (etaleRingedToposCompositionIso (g.vcomp f) h hA hC hD).toGeometricIso.beta.hom.app F ≫
        (etaleRingedToposCompositionIso f g hA hB hC).toGeometricIso.beta.hom.app
          ((inducedEtaleRingedToposMorphism h hC hD).geometric.R.obj F) :=
  etaleRingedToposCompositionIso_beta_assoc_aux f g h e hA hB hC hD F _
    (fun V Q x τ τ' hτ => eqToHom_directImage_apply _ _ e hA hD F V Q x τ τ' hτ)

end HodgeAtoms.Stack
