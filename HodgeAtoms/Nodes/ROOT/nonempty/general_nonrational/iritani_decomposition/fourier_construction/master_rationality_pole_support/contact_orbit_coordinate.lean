module

public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_factorization_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_point_closure
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import StacksFrontier.AlgebraicGeometry.Thickenings.Existence.Affine
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "pt" K:max => Spec (CommRingCat.of K)
local notation "M" => Pseudofunctor.CoGrothendieck.map
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

theorem contact_orbit_coordinate {S : Scheme.{0}} [S.IsSeparated] [CompactSpace S]
    [IsLocallyNoetherian S] (Y : StackOver S) (hY : IsSeparatedDMFiniteType Y)
    {K : Type} [Field K] (y : Y.X.toSchPseudofunctor.obj ⟨op (pt K)⟩) (σ : K →+* K) :
    let i := algebraMap K (AlgebraicClosure K)
    (∃ (w : Y.X.toSchPseudofunctor.obj ⟨op (pt (AlgebraicClosure K))⟩)
      (p q : (⟨pt (AlgebraicClosure K),w⟩ : Y.X.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨pt K,y⟩),
      p.base = Spec.map (CommRingCat.ofHom i) ∧
      q.base = Spec.map (CommRingCat.ofHom (i.comp σ))) ∨
    (∃ c : K, σ c ≠ c ∧
      ∀ (F : Type) [Field F] (z : Y.X.toSchPseudofunctor.obj ⟨op (pt F)⟩)
      (p r : (⟨pt F,z⟩ : Y.X.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨pt K,y⟩),
      p.base.appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom c) =
        r.base.appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom c)) := by
  classical
  intro alg
  let ξ : StackPoints Y.X := StackPoints.ofObj y (IsLocalRing.closedPoint K)
  obtain ⟨W, U, a, haE, haS, hξcl⟩ := contact_point_closure Y hY ξ
  have hξ : ∃ (U : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t ∧
      IsRepresentableWith (HoldsViaSome @Surjective) t ∧
      closure {ξ} = Set.range (StackPoints.ofScheme
        (t.vcomp (ClosedSubstack.inclusionOver Y W.W).left)) :=
    ⟨U, a, haE, haS, hξcl⟩
  obtain ⟨x, g, ⟨hix⟩, hg⟩ := coarseGenericFactorization_exists Y W ξ hξ
    (Spec (CommRingCat.of K)) y inferInstance (fun t => by
      show StackPoints.ofObj y t =
        StackPoints.ofObj y (IsLocalRing.closedPoint K)
      congr 1
      exact Subsingleton.elim _ _)
  let c := selectedCoarseDenseAffineOpen Y W
  let V := c.2.2.1
  haveI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties Y W).2.2
  haveI : IsAffine V := (selectedCoarseDenseAffineOpen_properties Y W).1
  let incl := (ClosedSubstack.inclusionOver Y W.W).left
  let π := c.2.1.left
  let j := c.2.2.2.1
  let u : Spec (CommRingCat.of K) ⟶ V := g ≫ V.fromSpecStalk (genericPoint V)
  have hBij : IsGeometricPointBijection W.W.toStack c.1.left π :=
    c.2.2.2.2.2.2.2.1.2
  have hGen' : ConcreteCategory.hom (j.app (op (Spec (CommRingCat.of K)))) u =
      HodgeAtoms.Stack.pt c.1.left.obj
        ((π.app (.mk (op (Spec (CommRingCat.of K))))).toFunctor.obj x) := hg
  have hNat : ∀ (F : Type) [Field F]
      (q : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of K)),
      HodgeAtoms.Stack.pt c.1.left.obj
          ((π.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj
            ((W.W.toStack.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)) =
        c.1.left.obj.map q.op
          (HodgeAtoms.Stack.pt c.1.left.obj
            ((π.app (.mk (op (Spec (CommRingCat.of K))))).toFunctor.obj x)) := by
    intro F _ q
    have hIso := (Cat.Hom.toNatIso (π.naturality q.op.toLoc)).app x
    exact hom_eq c.1.left.obj hIso.hom
  have hJ : ∀ (F : Type) [Field F]
      (q : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of K)),
      c.1.left.obj.map q.op
          (ConcreteCategory.hom (j.app (op (Spec (CommRingCat.of K)))) u) =
        ConcreteCategory.hom (j.app (op (Spec (CommRingCat.of F)))) (q ≫ u) := by
    intro F _ q
    have h : ConcreteCategory.hom (j.app (op (Spec (CommRingCat.of K))) ≫ c.1.left.obj.map q.op)
          u =
        ConcreteCategory.hom ((yoneda.obj V).map q.op ≫
            j.app (op (Spec (CommRingCat.of F)))) u := by
      rw [j.naturality q.op]
    simpa using h
  have hju : ∀ (F : Type) [Field F]
      (q : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of K)),
      ConcreteCategory.hom (j.app (op (Spec (CommRingCat.of F)))) (q ≫ u) =
        HodgeAtoms.Stack.pt c.1.left.obj
          ((π.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj
            ((W.W.toStack.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)) := by
    intro F _ q
    calc ConcreteCategory.hom (j.app (op (Spec (CommRingCat.of F)))) (q ≫ u)
        = c.1.left.obj.map q.op
            (ConcreteCategory.hom (j.app (op (Spec (CommRingCat.of K)))) u) := (hJ F q).symm
      _ = c.1.left.obj.map q.op
            (HodgeAtoms.Stack.pt c.1.left.obj
              ((π.app (.mk (op (Spec (CommRingCat.of K))))).toFunctor.obj x)) := by
            rw [hGen']
      _ = HodgeAtoms.Stack.pt c.1.left.obj
            ((π.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj
              ((W.W.toStack.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x)) :=
          (hNat F q).symm
  let aa : Spec (CommRingCat.of (AlgebraicClosure K)) ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom alg)
  let bb : Spec (CommRingCat.of (AlgebraicClosure K)) ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom (alg.comp σ))
  by_cases hcase : aa ≫ u = bb ≫ u
  · refine Or.inl ?_
    have heq : HodgeAtoms.Stack.pt c.1.left.obj
          ((π.app (.mk (op (Spec (CommRingCat.of (AlgebraicClosure K)))))).toFunctor.obj
            ((W.W.toStack.toSchPseudofunctor.map aa.op.toLoc).toFunctor.obj x)) =
        HodgeAtoms.Stack.pt c.1.left.obj
          ((π.app (.mk (op (Spec (CommRingCat.of (AlgebraicClosure K)))))).toFunctor.obj
            ((W.W.toStack.toSchPseudofunctor.map bb.op.toLoc).toFunctor.obj x)) :=
      (hju (AlgebraicClosure K) aa).symm.trans
        ((by rw [hcase] :
          ConcreteCategory.hom (j.app (op (Spec (CommRingCat.of (AlgebraicClosure K))))) (aa ≫ u) =
            ConcreteCategory.hom (j.app (op (Spec (CommRingCat.of (AlgebraicClosure K)))))
              (bb ≫ u)).trans (hju (AlgebraicClosure K) bb))
    obtain ⟨eW⟩ := IsGeometricPointBijection.nonempty_iso_obj hBij (AlgebraicClosure K) heq
    have ey : ((Y.X.toSchPseudofunctor.map aa.op.toLoc).toFunctor.obj y) ≅
        ((Y.X.toSchPseudofunctor.map bb.op.toLoc).toFunctor.obj y) := by
      have hnatA : ((incl.app (.mk (op (Spec (CommRingCat.of (AlgebraicClosure K)))))).toFunctor.obj
            ((W.W.toStack.toSchPseudofunctor.map aa.op.toLoc).toFunctor.obj x)) ≅
          (Y.X.toSchPseudofunctor.map aa.op.toLoc).toFunctor.obj
            ((incl.app (.mk (op (Spec (CommRingCat.of K))))).toFunctor.obj x) :=
        (Cat.Hom.toNatIso (incl.naturality aa.op.toLoc)).app x
      have hnatB : ((incl.app (.mk (op (Spec (CommRingCat.of (AlgebraicClosure K)))))).toFunctor.obj
            ((W.W.toStack.toSchPseudofunctor.map bb.op.toLoc).toFunctor.obj x)) ≅
          (Y.X.toSchPseudofunctor.map bb.op.toLoc).toFunctor.obj
            ((incl.app (.mk (op (Spec (CommRingCat.of K))))).toFunctor.obj x) :=
        (Cat.Hom.toNatIso (incl.naturality bb.op.toLoc)).app x
      exact (Y.X.toSchPseudofunctor.map aa.op.toLoc).toFunctor.mapIso hix.symm ≪≫
        hnatA.symm ≪≫
        (incl.app (.mk (op (Spec (CommRingCat.of (AlgebraicClosure K)))))).toFunctor.mapIso eW ≪≫
        hnatB ≪≫
        (Y.X.toSchPseudofunctor.map bb.op.toLoc).toFunctor.mapIso hix
    exact ⟨(Y.X.toSchPseudofunctor.map aa.op.toLoc).toFunctor.obj y, ⟨aa, 𝟙 _⟩, ⟨bb, ey.hom⟩,
      rfl, rfl⟩
  · refine Or.inr ?_
    have hne : (aa ≫ u).appTop.hom ≠ (bb ≫ u).appTop.hom := by
      intro hh
      exact hcase (Stacks.Thickenings.hom_ext_of_appTop_eq _ _ hh)
    obtain ⟨s, hs⟩ : ∃ s : Γ(V, ⊤),
        (aa ≫ u).appTop.hom s ≠ (bb ≫ u).appTop.hom s := by
      by_contra hc
      push_neg at hc
      exact hne (DFunLike.ext _ _ hc)
    let d : K := (Scheme.ΓSpecIso (CommRingCat.of K)).hom (u.appTop s)
    have hd : (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom d = u.appTop s :=
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of K)).hom_inv_id _
    have hnat : ∀ (l : K →+* AlgebraicClosure K),
        (Spec.map (CommRingCat.ofHom l)).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom d) =
          (Scheme.ΓSpecIso (CommRingCat.of (AlgebraicClosure K))).inv.hom (l d) :=
      fun l => (ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom l)) d).symm
    have happ : ∀ {A B C : Scheme} (f : A ⟶ B) (g : B ⟶ C) (t : Γ(C, ⊤)),
        (f ≫ g).appTop.hom t = f.appTop.hom (g.appTop.hom t) :=
      fun f g t => by rw [Scheme.Hom.comp_appTop]; rfl
    have hσd : σ d ≠ d := by
      intro hσ
      apply hs
      calc (aa ≫ u).appTop.hom s = aa.appTop.hom (u.appTop s) :=
            happ _ _ s
        _ = aa.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom d) := by rw [← hd]
        _ = (Scheme.ΓSpecIso (CommRingCat.of (AlgebraicClosure K))).inv.hom (alg d) :=
            hnat alg
        _ = (Scheme.ΓSpecIso (CommRingCat.of (AlgebraicClosure K))).inv.hom
              ((alg.comp σ) d) := by rw [RingHom.comp_apply, hσ]
        _ = bb.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom d) := (hnat _).symm
        _ = bb.appTop.hom (u.appTop s) := by rw [hd]
        _ = (bb ≫ u).appTop.hom s := (happ _ _ s).symm
    have hj : (@IsOpenImmersion).presheaf j := c.2.2.2.2.2.2.2.2.2.1
    have hMono_j : Mono j := by
      apply MorphismProperty.presheaf_mono_of_le (P := @IsOpenImmersion) _ hj
      intro A B f hf
      exact (inferInstance : Mono f)
    refine ⟨d, hσd, ?_⟩
    intro F _ z p r
    have e1 : ((Y.X.toSchPseudofunctor.map p.base.op.toLoc).toFunctor.obj y) ≅
        ((Y.X.toSchPseudofunctor.map r.base.op.toLoc).toFunctor.obj y) :=
      (asIso p.fiber).symm ≪≫ (asIso r.fiber)
    have hnatP : ((incl.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map p.base.op.toLoc).toFunctor.obj x)) ≅
        (Y.X.toSchPseudofunctor.map p.base.op.toLoc).toFunctor.obj
          ((incl.app (.mk (op (Spec (CommRingCat.of K))))).toFunctor.obj x) :=
      (Cat.Hom.toNatIso (incl.naturality p.base.op.toLoc)).app x
    have hnatR : ((incl.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map r.base.op.toLoc).toFunctor.obj x)) ≅
        (Y.X.toSchPseudofunctor.map r.base.op.toLoc).toFunctor.obj
          ((incl.app (.mk (op (Spec (CommRingCat.of K))))).toFunctor.obj x) :=
      (Cat.Hom.toNatIso (incl.naturality r.base.op.toLoc)).app x
    have eY : ((incl.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map p.base.op.toLoc).toFunctor.obj x)) ≅
        ((incl.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map r.base.op.toLoc).toFunctor.obj x)) :=
      hnatP ≪≫
        (Y.X.toSchPseudofunctor.map p.base.op.toLoc).toFunctor.mapIso hix ≪≫
        e1 ≪≫
        (Y.X.toSchPseudofunctor.map r.base.op.toLoc).toFunctor.mapIso hix.symm ≪≫
        hnatR.symm
    have eWx : ((W.W.toStack.toSchPseudofunctor.map p.base.op.toLoc).toFunctor.obj x) ≅
        ((W.W.toStack.toSchPseudofunctor.map r.base.op.toLoc).toFunctor.obj x) :=
      { hom := ObjectProperty.homMk eY.hom
        inv := ObjectProperty.homMk eY.inv
        hom_inv_id := by
          rw [← ObjectProperty.homMk_comp, eY.hom_inv_id]
          rfl
        inv_hom_id := by
          rw [← ObjectProperty.homMk_comp, eY.inv_hom_id]
          rfl }
    have hpt : HodgeAtoms.Stack.pt c.1.left.obj
          ((π.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj
            ((W.W.toStack.toSchPseudofunctor.map p.base.op.toLoc).toFunctor.obj x)) =
        HodgeAtoms.Stack.pt c.1.left.obj
          ((π.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj
            ((W.W.toStack.toSchPseudofunctor.map r.base.op.toLoc).toFunctor.obj x)) :=
      hom_eq c.1.left.obj
        ((π.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.map eWx.hom)
    have hj_eq : ConcreteCategory.hom (j.app (op (Spec (CommRingCat.of F)))) (p.base ≫ u) =
        ConcreteCategory.hom (j.app (op (Spec (CommRingCat.of F)))) (r.base ≫ u) :=
      (hju F p.base).trans (hpt.trans (hju F r.base).symm)
    have hyon : yoneda.map (p.base ≫ u) ≫ j = yoneda.map (r.base ≫ u) ≫ j := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
      exact hj_eq
    have hgu : p.base ≫ u = r.base ≫ u :=
      yoneda.map_injective ((cancel_mono j).mp hyon)
    calc p.base.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom d)
        = p.base.appTop.hom (u.appTop s) := by rw [hd]
      _ = (p.base ≫ u).appTop.hom s := (happ _ _ s).symm
      _ = (r.base ≫ u).appTop.hom s := by rw [hgu]
      _ = r.base.appTop.hom (u.appTop s) := happ _ _ s
      _ = r.base.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom d) := by rw [← hd]

end HodgeAtoms.Stack
