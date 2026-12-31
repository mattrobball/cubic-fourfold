module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_postcomp.stable_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.intro.api

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The object `x` over the scheme `T`, in the total category. -/
local notation "at(" T "," x ")" => CoGrothendieck.mk T x
set_option quotPrecheck false in
/-- The value of a map of stacks at an object over `T`. -/
local notation "val(" f "," T "," x ")" =>
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)).obj x
set_option quotPrecheck false in
/-- The value of an arrow between maps of stacks at an object over `T`. -/
local notation "cell(" c "," T "," x ")" =>
  (Cat.Hom₂.toNatTrans (Pseudofunctor.StrongTrans.Modification.app (Pseudofunctor.StrongTrans.Hom.as c) ⟨op T⟩)).app x

/-- **The Cartesian square of universal curves for a map of targets.** Isomorphisms between the curves of the stable maps to
`Y` and the curves of their images under `g`, natural and compatible with bases and marks, give a Cartesian square of
universal curves over `g`, which keeps points and marks. -/
theorem exists_cartesian_of_stable_curve_maps {Y A : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}
    {d : H₂(A)} (g : StackOver.Hom M(Y,n,β) M(A,n,d))
    (l : ∀ z, (stableMapCurve Y n β).obj z ⟶ (stableMapCurve A n d).obj ((CoGrothendieck.map g.left).obj z))
    (iso : ∀ z, IsIso (l z))
    (nat : ∀ z w (f : z ⟶ w), (stableMapCurve Y n β).map f ≫ l w =
      l z ≫ (stableMapCurve A n d).map ((CoGrothendieck.map g.left).map f))
    (hl : ∀ z, l z ≫ stableMapCurveBase ((CoGrothendieck.map g.left).obj z) =
      stableMapCurveBase z ≫ eqToHom (coGrothendieckMap_obj_base g.left z).symm)
    (hk : ∀ i z, (stableMapCurveMark i z).1 ≫ l z = eqToHom (coGrothendieckMap_obj_base g.left z).symm ≫
      (stableMapCurveMark i ((CoGrothendieck.map g.left).obj z)).1)
    {hY : IsDeligneMumford M(Y,n,β).X} {hA : IsDeligneMumford M(A,n,d).X}
    (V : StableMapMarkedCotangentPresentation Y n β hY) (W : StableMapMarkedCotangentPresentation A n d hA)
    (A₁ : SectionStack (stableMapCurve Y n β) stableMapCurveBase stableMapCurve_isPullback
      (U := V.U.toSchPseudofunctor) V.π)
    (e₁ : ∀ (T : Scheme.{0}) (m : M(Y,n,β).X.toSchPseudofunctor.obj ⟨op T⟩) (i : Fin n)
      (θ : m ≅ val(V.π,T,val((V.σ i),T,m))), (stableMapCurveMark i at(T,m)).1 ≫
        (stableMapCurve Y n β).map ((CoGrothendieck.ι _ T).map θ.hom) = (A₁.point at(T,val((V.σ i),T,m))).1)
    (A₂ : SectionStack (stableMapCurve A n d) stableMapCurveBase stableMapCurve_isPullback
      (U := W.U.toSchPseudofunctor) W.π)
    (e₂ : ∀ (T : Scheme.{0}) (m : M(A,n,d).X.toSchPseudofunctor.obj ⟨op T⟩) (i : Fin n)
      (θ : m ≅ val(W.π,T,val((W.σ i),T,m))), (stableMapCurveMark i at(T,m)).1 ≫
        (stableMapCurve A n d).map ((CoGrothendieck.ι _ T).map θ.hom) = (A₂.point at(T,val((W.σ i),T,m))).1) :
    ∃ (b : V.U.toSchPseudofunctor ⟶ W.U.toSchPseudofunctor)
      (c : b ≫ (show W.U.toSchPseudofunctor ⟶ M(A,n,d).X.toSchPseudofunctor from W.π) ≅
        (show V.U.toSchPseudofunctor ⟶ M(Y,n,β).X.toSchPseudofunctor from V.π) ≫ g.left),
      IsTwoCartesian b V.π W.π g.left ∧
      (∀ (T : Scheme.{0}) (x : V.U.toSchPseudofunctor.obj ⟨op T⟩),
        (A₁.point at(T,x)).1 ≫ l at(T,val(V.π,T,x)) ≫
          (stableMapCurve A n d).map ((CoGrothendieck.ι M(A,n,d).X.toSchPseudofunctor T).map cell(c.inv,T,x)) =
            (A₂.point at(T,val(b,T,x))).1) ∧
      ∀ i, Nonempty ((show M(Y,n,β).X.toSchPseudofunctor ⟶ V.U.toSchPseudofunctor from V.σ i) ≫ b ≅
        g.left ≫ (show M(A,n,d).X.toSchPseudofunctor ⟶ W.U.toSchPseudofunctor from W.σ i)) :=
  exists_cartesian_of_curve_maps g.left V.π W.π (stableMapCurve Y n β) stableMapCurveBase stableMapCurve_isPullback
    (stableMapCurve A n d) stableMapCurveBase stableMapCurve_isPullback A₁ A₂ l iso nat hl V.σ W.σ
    V.section_comp_proj_iso W.section_comp_proj_iso (fun i z => (stableMapCurveMark i z).1)
    (fun i z => (stableMapCurveMark i z).1) (fun i T m θ => e₁ T m i θ) (fun i T m θ => e₂ T m i θ) hk

end HodgeAtoms
