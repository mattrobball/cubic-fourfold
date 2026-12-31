module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.same_quotient
public import StacksFrontier.AlgebraicGeometry.Recovery27.Presentation
public import StacksFrontier.AlgebraicGeometry.Recovery27.Functor
public import StacksFrontier.AlgebraicGeometry.Recovery27.GrassmannianScheme
public import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.QuasiAffine
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.framed_grassmannian
import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.UniversalPresentation
import StacksFrontier.AlgebraicGeometry.GrassmannianScheme.Proper
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.Monomorphism
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.QuasiAffineQuasiFinite
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.QuasiAffineStability

public section
universe u
open CategoryTheory Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.Grassmannian

namespace HodgeAtoms.Stack

/-- The class of the pullback of a quotient is the composite with the classifying map. -/
theorem classifying_comp {H T : Scheme.{u}} {k n : ℕ} (a : T ⟶ H) (q : QuotientPresentation H k n)
    (f : H ⟶ scheme.{u} k n)
    (hf : (functorData.{u} k n).objEquiv H ((schemeRepresentableBy k n).homEquiv f) = ⟦q⟧) :
    (functorData.{u} k n).objEquiv T ((schemeRepresentableBy k n).homEquiv (a ≫ f)) =
      ⟦pullbackPresentation a q⟧ := by
  obtain ⟨q', hq', e', he'⟩ := (functorData.{u} k n).map_isPullback a q
  obtain ⟨e, he⟩ := pullbackPresentation_isPullback a q
  rw [((functorData.{u} k n).objEquiv H).symm_apply_eq.mpr hf.symm] at hq'
  refine ((congrArg _ ((schemeRepresentableBy k n).homEquiv_comp a f)).trans hq').trans ?_
  refine Quotient.sound (.rel _ _ ⟨e'.symm ≪≫ e, ?_⟩)
  have h' := (Iso.inv_comp_eq (pullbackFreeIso a n)).mpr he'
  have h := (Iso.inv_comp_eq (pullbackFreeIso a n)).mpr he
  refine (congrArg (fun k => k ≫ e'.inv ≫ e.hom) h'.symm).trans (Eq.trans ?_ h)
  refine (Category.assoc _ _ _).trans (congrArg (fun k => (pullbackFreeIso a n).inv ≫ k) ?_)
  exact (Category.assoc _ _ _).trans (congrArg (fun k => _ ≫ k) (e'.hom_inv_id_assoc e.hom))

/-- If the pullbacks of a presented quotient have the same class, they are the same quotient. -/
theorem sameQuotient_of_classifying {H T : Scheme.{u}} {k n : ℕ} (a b : T ⟶ H)
    (q : QuotientPresentation H k n)
    (h : (⟦pullbackPresentation a q⟧ : Points T k n) = ⟦pullbackPresentation b q⟧) :
    SameQuotient a b q.map := by
  obtain ⟨θ, hθ⟩ := QuotientPresentation.isomorphic_of_mk_eq h
  obtain ⟨ea, ha⟩ := pullbackPresentation_isPullback a q
  obtain ⟨eb, hb⟩ := pullbackPresentation_isPullback b q
  have ha' := (Iso.inv_comp_eq (pullbackFreeIso a n)).mpr ha
  have hb' := (Iso.inv_comp_eq (pullbackFreeIso b n)).mpr hb
  refine (sameQuotient_iff _ _ _).mpr ⟨ea ≪≫ θ ≪≫ eb.symm, ?_⟩
  have key : ((pullbackFreeIso a n).inv ≫ (Scheme.Modules.pullback a).map q.map ≫ ea.hom) ≫
      θ.hom ≫ eb.inv = (pullbackFreeIso b n).inv ≫ (Scheme.Modules.pullback b).map q.map := by
    refine (congrArg (fun k => k ≫ θ.hom ≫ eb.inv) ha').trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (fun k => k ≫ eb.inv) (hθ.trans hb'.symm)).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (fun k => (pullbackFreeIso b n).inv ≫ k) ?_)
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun k => _ ≫ k) eb.hom_inv_id).trans (Category.comp_id _))
  refine Eq.trans ?_ key
  exact ((Category.assoc _ _ _).trans (congrArg (fun k => _ ≫ k) (Category.assoc _ _ _))).symm

/-- A map to a Grassmannian whose quotient separates the points of a separated scheme of finite
type over an affine base is quasi-affine. -/
theorem isQuasiAffineHom_of_separates {H S : Scheme.{u}} (s : H ⟶ S) [IsAffine S] [IsSeparated s]
    [LocallyOfFiniteType s] [QuasiCompact s] {k n : ℕ} (q : QuotientPresentation H k n)
    (hsep : ∀ ⦃T : Scheme.{u}⦄ (a b : T ⟶ H), a ≫ s = b ≫ s → SameQuotient a b q.map → a = b)
    (f : H ⟶ scheme.{u} k n)
    (hf : (functorData.{u} k n).objEquiv H ((schemeRepresentableBy k n).homEquiv f) = ⟦q⟧) :
    Stacks.AlgebraicGeometry.IsQuasiAffineHom f := by
  let l : H ⟶ pullback (terminal.from (scheme.{u} k n)) (terminal.from S) :=
    pullback.lift f s (terminal.hom_ext _ _)
  have h1 : l ≫ pullback.fst _ _ = f := pullback.lift_fst _ _ _
  have h2 : l ≫ pullback.snd _ _ = s := pullback.lift_snd _ _ _
  have hm : Mono l := ⟨fun a b hab => by
    refine hsep a b ?_ (sameQuotient_of_classifying a b q ?_)
    · rw [← h2, ← Category.assoc, hab, Category.assoc]
    · refine (classifying_comp a q f hf).symm.trans (Eq.trans ?_ (classifying_comp b q f hf))
      rw [← h1, ← Category.assoc, hab, Category.assoc]⟩
  have hs : IsSeparated (pullback.snd (terminal.from (scheme.{u} k n)) (terminal.from S)) :=
    inferInstance
  have : LocallyOfFiniteType (l ≫ pullback.snd _ _) := h2 ▸ inferInstance
  have hl : LocallyOfFiniteType l := locallyOfFiniteType_of_comp l (pullback.snd _ _)
  have : QuasiCompact (l ≫ pullback.snd _ _) := h2 ▸ inferInstance
  have hc : QuasiCompact l := QuasiCompact.of_comp l (pullback.snd _ _)
  have hq := Stacks.AlgebraicGeometry.isSeparated_and_locallyQuasiFinite_of_mono l
  have := hq.1
  have := hq.2
  have hla : Stacks.AlgebraicGeometry.IsQuasiAffineHom l :=
    Stacks.AlgebraicGeometry.isQuasiAffineHom_of_locallyQuasiFinite l
  have hS : IsAffineHom (terminal.from S) := isAffineHom_of_isAffine _
  have hfst : IsAffineHom (pullback.fst (terminal.from (scheme.{u} k n)) (terminal.from S)) :=
    (isAffineHom_isStableUnderBaseChange.{u}).of_isPullback
      (IsPullback.of_hasPullback _ _).flip hS
  exact h1 ▸ MorphismProperty.comp_mem
    (@Stacks.AlgebraicGeometry.IsQuasiAffineHom : MorphismProperty Scheme.{u}) l _ hla
    (Stacks.AlgebraicGeometry.isQuasiAffineHom_of_isAffineHom _)

/-- Let `H` be a separated scheme of finite type over an affine base and `q` a quotient of a free
module on `H` that separates points. If `U` is affine over `H` and the pullback of the quotient
module to `U` is free, then `U` is quasi-affine. -/
theorem isQuasiAffine_of_separates {H S U : Scheme.{u}} (s : H ⟶ S) [IsAffine S] [IsSeparated s]
    [LocallyOfFiniteType s] [QuasiCompact s] {k n : ℕ} (q : QuotientPresentation H k n)
    (hsep : ∀ ⦃T : Scheme.{u}⦄ (a b : T ⟶ H), a ≫ s = b ≫ s → SameQuotient a b q.map → a = b)
    (g : U ⟶ H) [IsAffineHom g]
    (e : Nonempty ((Scheme.Modules.pullback g).obj q.target ≅
      SheafOfModules.free (R := U.ringCatSheaf) (ULift.{u} (Fin (n - k))))) :
    U.IsQuasiAffine := by
  obtain ⟨e⟩ := e
  let f : H ⟶ scheme.{u} k n :=
    (schemeRepresentableBy k n).homEquiv.symm (((functorData.{u} k n).objEquiv H).symm ⟦q⟧)
  have hf : (functorData.{u} k n).objEquiv H ((schemeRepresentableBy k n).homEquiv f) = ⟦q⟧ :=
    (congrArg (fun x => (functorData.{u} k n).objEquiv H x)
      ((schemeRepresentableBy k n).homEquiv.apply_symm_apply _)).trans
      (((functorData.{u} k n).objEquiv H).apply_symm_apply _)
  obtain ⟨eg, -⟩ := pullbackPresentation_isPullback g q
  exact quasiAffineOfFramedGrassmannian (g ≫ f)
    (MorphismProperty.comp_mem
      (@Stacks.AlgebraicGeometry.IsQuasiAffineHom : MorphismProperty Scheme.{u}) g f
      (Stacks.AlgebraicGeometry.isQuasiAffineHom_of_isAffineHom g)
      (isQuasiAffineHom_of_separates s q hsep f hf))
    (pullbackPresentation g q) (classifying_comp g q f hf) (eg.symm ≪≫ e)

end HodgeAtoms.Stack
