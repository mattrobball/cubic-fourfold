module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.classifying_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
set_option quotPrecheck false
local notation "ev[" f "," T "," x "]" => ((f).hom.as.app T).toNatTrans.app x

/-- Transport the domain isomorphism to the prestable base used by the obstruction
theory. Its image on the two presentations is the prescribed map of schemes. -/
theorem bigJFixed_marked_family {X Y : SchPseudofunctor.{0}} {n : ℕ}
    {B C D E : StackInGroupoids.{0}} {q : StackInGroupoids.Hom C B} {q₂ : StackInGroupoids.Hom E D}
    {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    {s₂ : StackInGroupoids.Hom D (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (l : CurveStackModel n q₂ s₂)
    (τ : X ⟶ Y) (g : Y ⟶ B.toSchPseudofunctor) (p : X ⟶ D.toSchPseudofunctor)
    (a : D.toSchPseudofunctor ⟶ B.toSchPseudofunctor) (σ : Equiv.Perm (Fin n))
    (ab : a ≫ m.b ≅ l.b ≫ markedCurveStackReindex n σ)
    (hs : Nonempty ((τ ≫ g) ≫ (show B.toSchPseudofunctor ⟶ _ from s) ≅
      (p ≫ a) ≫ (show B.toSchPseudofunctor ⟶ _ from s)))
    (K : CoGrothendieck Y ⥤ Scheme.{0}) (H : CoGrothendieck X ⥤ Scheme.{0})
    (j : ∀ z : CoGrothendieck Y, K.obj z ⟶ z.base) (k : ∀ z : CoGrothendieck X, H.obj z ⟶ z.base)
    (d : ∀ z : CoGrothendieck Y, Fin n → (z.base ⟶ K.obj z))
    (r : ∀ z : CoGrothendieck X, Fin n → (z.base ⟶ H.obj z))
    (t : ∀ z : CoGrothendieck Y,
      (m.family (fib[g,⟨op z.base⟩].obj z.fiber)).space.left.obj ≅ yoneda.obj (K.obj z))
    (v : ∀ z : CoGrothendieck X,
      (l.family (fib[p,⟨op z.base⟩].obj z.fiber)).space.left.obj ≅ yoneda.obj (H.obj z))
    (tb : ∀ z, (t z).hom ≫ yoneda.map (j z) =
      (m.family (fib[g,⟨op z.base⟩].obj z.fiber)).space.hom.hom)
    (vb : ∀ z, (v z).hom ≫ yoneda.map (k z) =
      (l.family (fib[p,⟨op z.base⟩].obj z.fiber)).space.hom.hom)
    (tm : ∀ z i, ((m.family (fib[g,⟨op z.base⟩].obj z.fiber)).marking i).hom ≫ (t z).hom =
      yoneda.map (d z i))
    (vm : ∀ z i, ((l.family (fib[p,⟨op z.base⟩].obj z.fiber)).marking i).hom ≫ (v z).hom =
      yoneda.map (r z i))
    (tn : ∀ {z w} (f : z ⟶ w),
      HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (g.vcomp m.b)).map f) ≫ (t w).hom =
        (t z).hom ≫ yoneda.map (K.map f))
    (vn : ∀ {z w} (f : z ⟶ w),
      HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (p.vcomp l.b)).map f) ≫ (v w).hom =
        (v z).hom ≫ yoneda.map (H.map f)) :
    let L := CoGrothendieck.map τ
    ∀ (u : ∀ z, K.obj (L.obj z) ≅ H.obj z),
      (∀ {z w} (f : z ⟶ w), K.map (L.map f) ≫ (u w).hom = (u z).hom ≫ H.map f) →
      (∀ z, (u z).hom ≫ k z = j (L.obj z)) →
      (∀ z i, d (L.obj z) i ≫ (u z).hom = r z (σ i)) →
    ∃ c : τ ≫ g ≅ p ≫ a, ∀ z : CoGrothendieck X,
      let y := fib[p,⟨op z.base⟩].obj z.fiber
      (m.familyMap ev[c,⟨op z.base⟩,z.fiber]).hom ≫
        (familyHom ev[ab,⟨op z.base⟩,y]).left.hom ≫
          eqToHom (congrArg (fun O => O.left.obj) (familyOf_markedCurveStackReindex_space σ
            (fib[l.b,⟨op z.base⟩].obj y))) ≫
          (v z).hom = (t (L.obj z)).hom ≫ yoneda.map ((u z).hom) := by
  intro L u hn hb hm
  obtain ⟨e,he⟩ := bigJFixed_classifying_cell (τ ≫ g ≫ m.b) (p ≫ l.b) σ
    (L ⋙ K) H (fun z => j (L.obj z)) k (fun z => d (L.obj z)) r
    (fun z => t (L.obj z)) v (fun z => tb (L.obj z)) vb
    (fun z => tm (L.obj z)) vm
    (fun {z w} f => (markedCurveTotalMap_map_comp τ (g ≫ m.b) f _).trans (tn (L.map f)))
    vn (NatIso.ofComponents u hn) hb hm
  obtain ⟨c,hc⟩ := bigJFixed_nocut_lift m.b s m.base_equiv τ g p a l.b
    (markedCurveStackReindex n σ) ab e hs
  refine ⟨c, fun z => ?_⟩
  refine Eq.trans ?_ (he z)
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  refine congrArg (· ≫ _) ?_
  exact (familyHom_comp_left_hom _ _).symm.trans
    (congrArg (fun f => (familyHom f).left.hom) (hc ⟨op z.base⟩ z.fiber))
end HodgeAtoms.Stack
