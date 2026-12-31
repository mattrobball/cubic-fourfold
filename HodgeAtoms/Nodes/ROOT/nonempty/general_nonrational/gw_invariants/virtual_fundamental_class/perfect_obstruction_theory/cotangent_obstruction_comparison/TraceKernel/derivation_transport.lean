module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal

public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Sheaf Opposite PresheafOfModulesOfCommRing
open TauCeti.SheafOfModules (ringCatSheaf)
universe u
set_option backward.isDefEq.respectTransparency false

/-- A derivation into restricted scalars across an invertible square
induces a map on the target differential module. -/
theorem traceKernel_derivation_transport
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A B R S : Sheaf J CommRingCat.{u}} (a : A ⟶ B) (b : R ⟶ S)
    (f : A ⟶ R) (g : B ⟶ S) [IsIso f] [IsIso g] (h : a ≫ g = f ≫ b)
    (X : SheafOfModules.{u} (ringCatSheaf S))
    (D : Derivation' ((SheafOfModules.restrictScalars
      ((sheafCompose J (forget₂ CommRingCat RingCat)).map g)).obj X).val a.hom) :
    ∃ l : (sheafDifferentialPair b).1 ⟶ X, ∀ U (x : B.obj.obj U),
      l.val.app U ((sheafDifferentialPair b).2.d (g.hom.app U x)) = D.d x := by
  have hi (U : Cᵒᵖ) (x : S.obj.obj U) : g.hom.app U ((inv g).hom.app U x) = x :=
    congrArg (fun k => k.hom.app U x) (IsIso.inv_hom_id g)
  have hj (U : Cᵒᵖ) (x : B.obj.obj U) : (inv g).hom.app U (g.hom.app U x) = x :=
    congrArg (fun k => k.hom.app U x) (IsIso.hom_inv_id g)
  have he : b ≫ inv g = inv f ≫ a := by
    rw [IsIso.comp_inv_eq, Category.assoc, h, IsIso.inv_hom_id_assoc]
  let D₀ (U : Cᵒᵖ) : B.obj.obj U →+ X.val.obj U := D.d
  let δ : Derivation' X.val b.hom :=
    { d := fun {U} => (D₀ U).comp ((inv g).hom.app U).hom.toAddMonoidHom
      d_mul := by
        intro U x y
        have hm (t z : B.obj.obj U) : D₀ U (t * z) =
            g.hom.app U t • D₀ U z + g.hom.app U z • D₀ U t := D.d_mul t z
        exact (congrArg (D₀ U) (((inv g).hom.app U).hom.map_mul x y)).trans
          ((hm _ _).trans (congrArg₂ (fun (u v : S.obj.obj U) =>
            u • D₀ U ((inv g).hom.app U y) + v • D₀ U ((inv g).hom.app U x)) (hi U x) (hi U y)))
      d_map := by
        intro U V k x
        have hn : (inv g).hom.app V (S.obj.map k x) = B.obj.map k ((inv g).hom.app U x) :=
          congrArg (fun t => t x) ((inv g).hom.naturality k)
        exact (congrArg (D₀ V) hn).trans (D.d_map k _)
      d_app := by
        intro U x
        have hn : (inv g).hom.app U (b.hom.app U x) = a.hom.app U ((inv f).hom.app U x) :=
          congrArg (fun k => k.hom.app U x) he
        exact (congrArg (D₀ U) hn).trans (D.d_app _) }
  obtain ⟨l, hl⟩ := (sheafDifferentialPair_universal b X).surjective δ
  exact ⟨l, fun U x => (congrArg (fun k => k.d (X := U) (g.hom.app U x)) hl).trans
    (congrArg (D₀ U) (hj U x))⟩

end HodgeAtoms.Stack
