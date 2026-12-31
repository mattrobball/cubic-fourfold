module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_of_fibred_functor
import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square
import HodgeAtoms.Nodes.def.stack_layer.total_square_transport
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.comparison_composition_geometric_cells.equivariant_total
public section

open CategoryTheory Opposite Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

universe u v w w' v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈

namespace HodgeAtoms.Stack
open AlgebraicGeometry
variable {F P H Y : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{w, w'}}

/-- A Cartesian model for the four prescribed maps gives a Cartesian square
with the specified comparison on every object of the total category. -/
theorem exists_twoCartesianSquareAt_fixed
    (hP : IsGroupoidValued P) (hH : IsGroupoidValued H) (hY : IsGroupoidValued Y)
    (q : P ⟶ H) (p : F ⟶ Y)
    (k : F ⟶ P) (t : Y ⟶ H)
    {TF : Type u₅} {TP : Type u₆} {TH : Type u₇} {TY : Type u₈}
    [Category.{v₅} TF] [Category.{v₆} TP] [Category.{v₇} TH] [Category.{v₈} TY]
    {K' : TF ⥤ TP} {Q' : TP ⥤ TH} {p' : TF ⥤ TY} {t' : TY ⥤ TH}
    (cF : F.CoGrothendieck ⥤ TF) (cP : P.CoGrothendieck ⥤ TP)
    (cH : H.CoGrothendieck ⥤ TH) (cY : Y.CoGrothendieck ⥤ TY)
    [cF.IsEquivalence] [cP.IsEquivalence] [cH.IsEquivalence] [cY.IsEquivalence]
    (eQ : CoGrothendieck.map q ⋙ cH ≅ cP ⋙ Q')
    (ep : CoGrothendieck.map p ⋙ cY ≅ cF ⋙ p')
    (eK : CoGrothendieck.map k ⋙ cP ≅ cF ⋙ K')
    (et : CoGrothendieck.map t ⋙ cH ≅ cY ⋙ t')
    (ε : K' ⋙ Q' ≅ p' ⋙ t')
    (full : ∀ {x y : TF} (n : K'.obj x ⟶ K'.obj y) (g : p'.obj x ⟶ p'.obj y),
      Q'.map n ≫ ε.hom.app y = ε.hom.app x ≫ t'.map g →
        ∃! h : x ⟶ y, K'.map h = n ∧ p'.map h = g)
    (ess : ∀ (y : TP) (c : TY) (ζ : Q'.obj y ≅ t'.obj c), ∃ (z : TF) (k : y ≅ K'.obj z)
      (l : c ≅ p'.obj z),
        Q'.map k.hom ≫ ε.hom.app z = ζ.hom ≫ t'.map l.hom) :
    ∃ S : TwoCartesianSquareAt q t k p, ∀ x : F.CoGrothendieck,
      cH.map (totalModificationComponent S.comm x).hom =
        eQ.hom.app ((CoGrothendieck.map k).obj x) ≫ Q'.map (eK.hom.app x) ≫
        ε.hom.app (cF.obj x) ≫ t'.map (ep.inv.app x) ≫
        et.inv.app ((CoGrothendieck.map p).obj x) := by
  let θ : (CoGrothendieck.map k ⋙ CoGrothendieck.map q) ⋙ cH ≅
      (CoGrothendieck.map p ⋙ CoGrothendieck.map t) ⋙ cH :=
    NatIso.ofComponents (fun x => eQ.app ((CoGrothendieck.map k).obj x) ≪≫
      Q'.mapIso (eK.app x) ≪≫ ε.app (cF.obj x) ≪≫ t'.mapIso (ep.app x).symm ≪≫
        (et.app ((CoGrothendieck.map p).obj x)).symm) (fun {x y} m => by
      have h1 := eQ.hom.naturality ((CoGrothendieck.map k).map m)
      have h2 := congrArg Q'.map (eK.hom.naturality m)
      have h3 := ε.hom.naturality (cF.map m)
      have h4 := congrArg t'.map (ep.inv.naturality m)
      have h5 := et.inv.naturality ((CoGrothendieck.map p).map m)
      dsimp only [Functor.comp_map, Functor.comp_obj] at h1 h2 h3 h4 h5
      rw [Q'.map_comp, Q'.map_comp] at h2
      rw [t'.map_comp, t'.map_comp] at h4
      dsimp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
        Iso.symm_hom, Iso.app_inv]
      simp only [Category.assoc]
      rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4, h5])
  let η : CoGrothendieck.map k ⋙ CoGrothendieck.map q ≅
      CoGrothendieck.map p ⋙ CoGrothendieck.map t := 
    NatIso.ofComponents (fun x => cH.preimageIso (θ.app x)) (fun {x y} m => cH.map_injective (by
      rw [cH.map_comp, cH.map_comp]
      exact (congrArg (_ ≫ ·) (cH.map_preimage _)).trans ((θ.hom.naturality m).trans
        (congrArg (· ≫ _) (cH.map_preimage _).symm))))
  have hη : ∀ x, cH.map (η.hom.app x) = eQ.hom.app ((CoGrothendieck.map k).obj x) ≫
      Q'.map (eK.hom.app x) ≫ ε.hom.app (cF.obj x) ≫ t'.map (ep.inv.app x) ≫
        et.inv.app ((CoGrothendieck.map p).obj x) := fun x => cH.map_preimage _
  let η₀ : CoGrothendieck.map (k ≫ q) ≅ CoGrothendieck.map (p ≫ t) :=
    CoGrothendieck.mapCompIso k q ≪≫ η ≪≫ (CoGrothendieck.mapCompIso p t).symm
  have hη₀ : ∀ x, η₀.hom.app x = η.hom.app x := fun x =>
    (Category.id_comp _).trans (Category.comp_id _)
  obtain ⟨cell, hcell⟩ := exists_strongTransIso_of_total_comp cH
    (u := k ≫ q) (v := p ≫ t) (Functor.isoWhiskerRight η₀ cH)
  have hc (x : F.CoGrothendieck) : (totalModificationComponent cell x).hom = η.hom.app x :=
    (cH.map_injective (hcell x : cH.map _ = cH.map (η₀.hom.app x))).trans (hη₀ x)
  have hcell' : ∀ (T : Scheme.{0}) (y : F.obj ⟨op T⟩),
      (CoGrothendieck.ι H T).map ((cell.hom.as.app ⟨op T⟩).toNatTrans.app y) =
        η.hom.app ⟨T, y⟩ := fun T y =>
    (totalModificationComponent_hom cell ⟨T, y⟩).symm.trans (hc _)
  obtain ⟨S, hS⟩ := exists_twoCartesianSquareAt_of_total q t k p hP hH hY cell η hcell'
    (fun β γ h => full_transport eK eQ ep et ε η hη full β γ h)
    (fun b c ι => ess_transport eK eQ ep et ε η hη ess b c ι)
  refine ⟨S, fun x => ?_⟩
  rw [hS, hc, hη]
end HodgeAtoms.Stack
