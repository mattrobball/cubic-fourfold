module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_full
import TauCeti.Examples.AlgebraicGeometry.AlgebraicSpace.Presentation
import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_separated
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiFiniteSeparatedRepresentable
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartLocality
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase
import StacksFrontier.AlgebraicGeometry.Spaces.ProperSmallerBase
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Properties

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open HodgeAtoms.Stack.StacksBridge
namespace HodgeAtoms.Stack
universe u

/-- A separated, locally quasi-finite algebraic space over a scheme is a scheme. -/
@[blueprint "separated_lqf_algebraic_space_scheme"]
theorem separatedLqf_algebraicSpaceScheme (S : Scheme.{u}) (F : SchemePresheaf.{u})
    (hF : Spaces.IsAlgebraicSpace F) (q : F ⟶ yoneda.obj S)
    (hq : IsSeparatedHom q) (π : EtalePresentation F)
    (hft : LocallyOfFiniteType (yoneda.preimage (π.a ≫ q)))
    (hlqf : LocallyQuasiFinite (yoneda.preimage (π.a ≫ q))) :
    ∃ (R : Scheme.{u}), Nonempty (yoneda.obj R ≅ F) := by
  classical
  let A : Set Scheme.{u} := {S, π.U}
  have hsmall : Small.{u} A := by
    dsimp [A]
    infer_instance
  letI : Small.{u} A := hsmall
  obtain ⟨B, hB⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing A
  have hS : B.Contains S := hB S (by simp [A])
  have hπ : B.Contains π.U := hB π.U (by simp [A])
  let G := (spaceRestriction B S hS F q).toFunctor
  have hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS G :=
    isAlgebraicSpace_spaceRestriction B S hS F hF q π hπ
  let T₀ : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Over.mk (𝟙 (B.obj hS))
  let f₀ := Stacks.AlgebraicGeometry.Space.toYonedaId B S hS G
  have hl : Stacks.AlgebraicGeometry.Space.IsLocallyQuasiFinite B S hS f₀ := by
    let P : MorphismProperty Scheme.{u} :=
      (@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) ⊓
        (@LocallyQuasiFinite.{u} : MorphismProperty Scheme.{u})
    have hP : Stacks.AlgebraicGeometry.IsEtaleLocalOnSourceAndTarget P :=
      Stacks.AlgebraicGeometry.isEtaleLocalOnSourceAndTarget_locallyOfFiniteType_inf_locallyQuasiFinite
    obtain ⟨V, x, e, he, key⟩ := exists_chart_spaceRestriction B S hS F q π hπ
    let hV : V ⟶ T₀ := Over.homMk V.hom (by simp [T₀])
    have hterm : IsTerminal (yoneda.obj T₀) :=
      (Over.mkIdTerminal (X := B.obj hS)).isTerminalObj yoneda _
    have hcomm : yoneda.map hV ≫ 𝟙 (yoneda.obj T₀) = yonedaEquiv.symm x ≫ f₀ :=
      hterm.hom_ext _ _
    have hpre : yoneda.preimage (π.a ≫ q) = yonedaEquiv (π.a ≫ q) := by
      rw [← yonedaEquiv_yoneda_map (yoneda.preimage (π.a ≫ q)), Functor.map_preimage]
    have hPV : P ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map hV) := by
      change P (B.inclusion.map V.hom)
      rw [← he]
      exact (P.cancel_left_of_respectsIso e.hom _).mpr (hpre ▸ ⟨hft, hlqf⟩)
    apply (Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_iff_surjectiveChart B S hS
      P hP hG (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T₀) f₀).mpr
    exact ⟨V, T₀, yonedaEquiv.symm x, 𝟙 _, hV, key _ π.isEtaleAtlas.etale,
      Stacks.AlgebraicGeometry.Space.presheaf_etale_id B S hS T₀,
      key _ π.isEtaleAtlas.surjective, hcomm, hPV⟩
  have hs : Stacks.AlgebraicGeometry.Space.IsSeparated B S hS f₀ := by
    let U : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Over.mk (𝟙 (B.obj hS))
    have hsep := (isSeparatedHom_iff_isSeparated_spaceRestriction B S hS U F hF q π hπ hG).mp hq
    have heq := Stacks.AlgebraicGeometry.Space.relocalizeToYoneda_eq B S S hS hS U.hom ⟨_, hG⟩
    have hcomp := (Stacks.AlgebraicGeometry.Space.isSeparated_isIso_comp_iff B S hS
      ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctorForgetIso B S S hS hS U.hom).inv.app
        ⟨_, hG⟩)
      (((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B S S hS hS U.hom).obj
        ⟨_, hG⟩).obj.hom)).symm
    rw [heq] at hcomp
    exact (Stacks.AlgebraicGeometry.Space.isSeparated_relocalizeToYoneda_iff B S S hS hS U.hom _ hG).mp
      (hcomp.mp hsep)
  have hrep : G.IsRepresentable :=
    Stacks.AlgebraicGeometry.Space.isRepresentable_of_locallyQuasiFinite_separated
      B S hS G (yoneda.obj T₀) hG
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T₀)
      f₀ (inferInstance) hl hs
  obtain ⟨T, hT⟩ := hrep.has_representation
  obtain ⟨rep⟩ := hT
  let D : Scheme.{u} := T.left.obj
  let r : D ⟶ S := B.inclusion.map T.hom
  have hD : B.Contains D := T.left.property
  let ι : Stacks.AlgebraicGeometry.BigFppfOver B S hS ⥤ Scheme.{u} := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS
  let RD := (spaceRestriction B S hS (yoneda.obj D) (yoneda.map r)).toFunctor
  let RX := (spaceRestriction B S hS F q).toFunctor
  let eRep : yoneda.obj T ≅ RX := Functor.RepresentableBy.toIso rep
  -- The restriction of h_D through h_r is the site-Yoneda of the representing object T.
  have hYon : ∃ e : RD ≅ yoneda.obj T,
      ∀ (Y : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ) (f : Y.unop ⟶ T), (e.inv.app Y f).1 = ι.map f := by
    classical
    let hmor : ∀ (Y : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (x : ι.obj Y ⟶ D),
        x ≫ r = B.inclusion.map Y.hom → (Y ⟶ T) :=
      fun Y x hx => Over.homMk (ObjectProperty.homMk x) (by
        apply B.inclusion.map_injective
        rw [Functor.map_comp]
        exact hx)
    have hmor_map : ∀ (Y : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (x : ι.obj Y ⟶ D)
        (hx : x ≫ r = B.inclusion.map Y.hom), ι.map (hmor Y x hx) = x := by
      intro Y x hx
      show B.inclusion.map (hmor Y x hx).left = x
      have hleft : (hmor Y x hx).left = ObjectProperty.homMk x := rfl
      rw [hleft]
      simp
    refine ⟨NatIso.ofComponents (fun Y => {
      hom := ↾fun x => hmor Y.unop x.1
        ((mem_spaceRestriction_iff B S hS (yoneda.obj D) (yoneda.map r) Y x.1).1 x.2)
      inv := ↾fun f => ⟨ι.map f, (mem_spaceRestriction_iff B S hS (yoneda.obj D) (yoneda.map r) Y
          (ι.map f)).2 (by
        show (yoneda.map r).app _ (ι.map f) = B.inclusion.map Y.unop.hom
        change ι.map f ≫ r = B.inclusion.map Y.unop.hom
        have hmap : (ι.map f : ι.obj Y.unop ⟶ D) = B.inclusion.map f.left := rfl
        rw [hmap, ← B.inclusion.map_comp, Over.w f])⟩
      hom_inv_id := by
        ext x
        apply Subtype.ext
        exact hmor_map Y.unop x.1
          ((mem_spaceRestriction_iff B S hS (yoneda.obj D) (yoneda.map r) Y x.1).1 x.2)
      inv_hom_id := by
        ext f
        apply ι.map_injective
        exact hmor_map Y.unop (ι.map f) (by
          have hmap : (ι.map f : ι.obj Y.unop ⟶ D) = B.inclusion.map f.left := rfl
          rw [hmap, ← B.inclusion.map_comp, Over.w f]) }) ?_, ?_⟩
    · intro Y Z f
      ext x
      apply ι.map_injective
      set a := RD.map f x with ha
      show ι.map (hmor Z.unop a.1
          ((mem_spaceRestriction_iff B S hS (yoneda.obj D) (yoneda.map r) Z a.1).1 a.2)) =
        ι.map (f.unop ≫ hmor Y.unop x.1
          ((mem_spaceRestriction_iff B S hS (yoneda.obj D) (yoneda.map r) Y x.1).1 x.2))
      rw [hmor_map Z.unop a.1
          ((mem_spaceRestriction_iff B S hS (yoneda.obj D) (yoneda.map r) Z a.1).1 a.2),
        Functor.map_comp,
        hmor_map Y.unop x.1
          ((mem_spaceRestriction_iff B S hS (yoneda.obj D) (yoneda.map r) Y x.1).1 x.2)]
      rfl
    · intro _ _
      rfl
  obtain ⟨eYon, -⟩ := hYon
  have hsheafD : Presheaf.IsSheaf Scheme.fppfTopology (yoneda.obj D) :=
    (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology (yoneda.obj D)).2
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj D))
  let πD : EtalePresentation (yoneda.obj D) :=
    { U := D, a := 𝟙 (yoneda.obj D),
      isEtaleAtlas := TauCeti.SpacePresentationExample.etaleAtlas_id D }
  let g : RD ⟶ RX := eYon.hom ≫ eRep.hom
  let ginv : RX ⟶ RD := eRep.inv ≫ eYon.inv
  obtain ⟨f, ⟨hf_over, hf_app⟩, -⟩ :=
    existsUnique_hom_of_spaceRestriction B S hS hsheafD hF.isSheaf (yoneda.map r) q πD hD g
  obtain ⟨finv, ⟨hfinv_over, hfinv_app⟩, -⟩ :=
    existsUnique_hom_of_spaceRestriction B S hS hF.isSheaf hsheafD q (yoneda.map r) π hπ ginv
  let idRD : RD ⟶ RD := 𝟙 RD
  let idRX : RX ⟶ RX := 𝟙 RX
  let idYD : yoneda.obj D ⟶ yoneda.obj D := 𝟙 (yoneda.obj D)
  let idXnt : F ⟶ F := 𝟙 F
  have hgg : g ≫ ginv = idRD := by
    calc g ≫ ginv
        = eYon.hom ≫ eRep.hom ≫ eRep.inv ≫ eYon.inv := by simp [g, ginv, Category.assoc]
      _ = eYon.hom ≫ eYon.inv := by rw [eRep.hom_inv_id_assoc]
      _ = idRD := eYon.hom_inv_id
  have hgg' : ginv ≫ g = idRX := by
    calc ginv ≫ g
        = eRep.inv ≫ eYon.inv ≫ eYon.hom ≫ eRep.hom := by simp [g, ginv, Category.assoc]
      _ = eRep.inv ≫ eRep.hom := by rw [eYon.inv_hom_id_assoc]
      _ = idRX := eRep.inv_hom_id
  have hunqD := existsUnique_hom_of_spaceRestriction B S hS hsheafD hsheafD
    (yoneda.map r) (yoneda.map r) πD hD idRD
  have hunqX := existsUnique_hom_of_spaceRestriction B S hS hF.isSheaf hF.isSheaf
    q q π hπ idRX
  have hPcompD : (f ≫ finv) ≫ yoneda.map r = yoneda.map r ∧
      ∀ (Y : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ) (x : RD.obj Y),
        (idRD.app Y x).1 = (f ≫ finv).app (op (ι.obj Y.unop)) x.1 := by
    refine ⟨?_, ?_⟩
    · rw [Category.assoc, hfinv_over, hf_over]
    · intro Y x
      calc (idRD.app Y x).1
          = ((g ≫ ginv).app Y x).1 := by rw [hgg]
        _ = (ginv.app Y (g.app Y x)).1 := by rw [NatTrans.comp_app_apply]
        _ = finv.app (op (ι.obj Y.unop)) (g.app Y x).1 := hfinv_app Y (g.app Y x)
        _ = finv.app (op (ι.obj Y.unop)) (f.app (op (ι.obj Y.unop)) x.1) := by
            rw [hf_app Y x]
        _ = (f ≫ finv).app (op (ι.obj Y.unop)) x.1 := by rw [NatTrans.comp_app_apply]
  have hPidD : idYD ≫ yoneda.map r = yoneda.map r ∧
      ∀ (Y : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ) (x : RD.obj Y),
        (idRD.app Y x).1 = idYD.app (op (ι.obj Y.unop)) x.1 := by
    refine ⟨Category.id_comp _, ?_⟩
    intro Y x
    rw [NatTrans.id_app RD Y, NatTrans.id_app (yoneda.obj D) (op (ι.obj Y.unop))]
    rw [ConcreteCategory.id_apply, ConcreteCategory.id_apply]
  have hcompD : f ≫ finv = idYD := hunqD.unique hPcompD hPidD
  have hPcompX : (finv ≫ f) ≫ q = q ∧
      ∀ (Y : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ) (y : RX.obj Y),
        (idRX.app Y y).1 = (finv ≫ f).app (op (ι.obj Y.unop)) y.1 := by
    refine ⟨?_, ?_⟩
    · rw [Category.assoc, hf_over, hfinv_over]
    · intro Y y
      calc (idRX.app Y y).1
          = ((ginv ≫ g).app Y y).1 := by rw [hgg']
        _ = (g.app Y (ginv.app Y y)).1 := by rw [NatTrans.comp_app_apply]
        _ = f.app (op (ι.obj Y.unop)) (ginv.app Y y).1 := hf_app Y (ginv.app Y y)
        _ = f.app (op (ι.obj Y.unop)) (finv.app (op (ι.obj Y.unop)) y.1) := by
            rw [hfinv_app Y y]
        _ = (finv ≫ f).app (op (ι.obj Y.unop)) y.1 := by rw [NatTrans.comp_app_apply]
  have hPidX : idXnt ≫ q = q ∧
      ∀ (Y : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ) (y : RX.obj Y),
        (idRX.app Y y).1 = idXnt.app (op (ι.obj Y.unop)) y.1 := by
    refine ⟨Category.id_comp _, ?_⟩
    intro Y y
    rw [NatTrans.id_app RX Y, NatTrans.id_app F (op (ι.obj Y.unop))]
    rw [ConcreteCategory.id_apply, ConcreteCategory.id_apply]
  have hcompX : finv ≫ f = idXnt := hunqX.unique hPcompX hPidX
  exact ⟨D, ⟨{ hom := f, inv := finv, hom_inv_id := hcompD, inv_hom_id := hcompX }⟩⟩

end HodgeAtoms.Stack
