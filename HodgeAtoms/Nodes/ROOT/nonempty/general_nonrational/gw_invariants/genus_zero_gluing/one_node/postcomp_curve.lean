module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.iff.api

/-! # The curve of a stable map does not change when the target is embedded -/

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β

/-- The map of total spaces along a composite of maps of stacks, computed in two steps. -/
theorem markedCurveTotalMap_map_comp {F G : SchPseudofunctor.{0}} {n : ℕ} (α : F ⟶ G)
    (β : G ⟶ markedCurveStack.{0} n) {z w : CoGrothendieck F} (f : z ⟶ w)
    {P : SchemePresheaf.{0}}
    (e : (familyOf ((CoGrothendieck.map β).obj ((CoGrothendieck.map α).obj w)).fiber).space.left.obj ⟶ P) :
    markedCurveTotalMap ((CoGrothendieck.map (α ≫ β)).map f) ≫ e =
      markedCurveTotalMap ((CoGrothendieck.map β).map ((CoGrothendieck.map α).map f)) ≫ e :=
  congrArg (fun k => markedCurveTotalMap k ≫ e) (coGrothendieck_map_comp_map α β f)

/-- Three commuting squares with invertible sides, the last one reversed, give a commuting square. -/
theorem comp_iso_trans_of_squares {C : Type*} [Category* C] {P P' Y Y' Z Z' Q Q' : C} {t : P ≅ Y}
    {t' : P' ≅ Y'} {c : Y ≅ Z} {c' : Y' ≅ Z'} {s : Q ≅ Z} {s' : Q' ≅ Z'} {μ : P ⟶ P'} {ν : Y ⟶ Y'}
    {ρ : Z ⟶ Z'} {ξ : Q ⟶ Q'} (h₁ : μ ≫ t'.hom = t.hom ≫ ν) (h₂ : c.hom ≫ ρ = ν ≫ c'.hom)
    (h₃ : ξ ≫ s'.hom = s.hom ≫ ρ) :
    μ ≫ (t' ≪≫ c' ≪≫ s'.symm).hom = (t ≪≫ c ≪≫ s.symm).hom ≫ ξ := by
  rw [← cancel_mono s'.hom]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, h₃,
    Iso.inv_hom_id_assoc, h₂]
  rw [← Category.assoc, h₁, Category.assoc]

/-- Let `γ : X ⟶ X'` be a map of stacks, and let `a` and `a'` be maps of `X` and `X'` to the stack of
marked curves whose curves are identified with given families of schemes. If the families are
isomorphic along `γ`, then `a` is isomorphic to `γ` followed by `a'`. -/
theorem nonempty_iso_of_models {X X' B B' : SchPseudofunctor.{0}} {n : ℕ} (γ : X ⟶ X')
    (q : X ⟶ B) (b : B ⟶ markedCurveStack.{0} n) (q' : X' ⟶ B') (b' : B' ⟶ markedCurveStack.{0} n)
    (K : CoGrothendieck X ⥤ Scheme.{0}) (K' : CoGrothendieck X' ⥤ Scheme.{0})
    (L : CoGrothendieck X → Scheme.{0}) (L' : CoGrothendieck X' → Scheme.{0})
    (e : ∀ z, L z = z.base) (e' : ∀ z, L' z = z.base)
    (p : ∀ z, K.obj z ⟶ L z) (p' : ∀ z, K'.obj z ⟶ L' z)
    (s : ∀ z (_ : Fin n), L z ⟶ K.obj z) (s' : ∀ z (_ : Fin n), L' z ⟶ K'.obj z)
    (t : ∀ z : CoGrothendieck X, (familyOf (fib[b,⟨op z.base⟩].obj (fib[q,⟨op z.base⟩].obj z.fiber))).space.left.obj ≅ yoneda.obj (K.obj z))
    (t' : ∀ z : CoGrothendieck X', (familyOf (fib[b',⟨op z.base⟩].obj (fib[q',⟨op z.base⟩].obj z.fiber))).space.left.obj ≅ yoneda.obj (K'.obj z))
    (tb : ∀ z, (t z).hom ≫ yoneda.map (p z ≫ eqToHom (e z)) = (familyOf (fib[b,⟨op z.base⟩].obj (fib[q,⟨op z.base⟩].obj z.fiber))).space.hom.hom)
    (tb' : ∀ z, (t' z).hom ≫ yoneda.map (p' z ≫ eqToHom (e' z)) = (familyOf (fib[b',⟨op z.base⟩].obj (fib[q',⟨op z.base⟩].obj z.fiber))).space.hom.hom)
    (tm : ∀ z (j : Fin n), ((familyOf (fib[b,⟨op z.base⟩].obj (fib[q,⟨op z.base⟩].obj z.fiber))).marking j).hom ≫ (t z).hom = yoneda.map (X := z.base) (eqToHom (e z).symm ≫ s z j))
    (tm' : ∀ z (j : Fin n), ((familyOf (fib[b',⟨op z.base⟩].obj (fib[q',⟨op z.base⟩].obj z.fiber))).marking j).hom ≫ (t' z).hom = yoneda.map (X := z.base) (eqToHom (e' z).symm ≫ s' z j))
    (tn : ∀ {z w : CoGrothendieck X} (f : z ⟶ w),
      markedCurveTotalMap ((CoGrothendieck.map (Pseudofunctor.StrongTrans.vcomp q b)).map f) ≫
        (t w).hom = (t z).hom ≫ yoneda.map (K.map f))
    (tn' : ∀ {z w : CoGrothendieck X'} (f : z ⟶ w),
      markedCurveTotalMap ((CoGrothendieck.map (Pseudofunctor.StrongTrans.vcomp q' b')).map f) ≫
        (t' w).hom = (t' z).hom ≫ yoneda.map (K'.map f))
    (c : ∀ z, K.obj z ≅ K'.obj ((CoGrothendieck.map γ).obj z))
    (h : ∀ z, L z = L' ((CoGrothendieck.map γ).obj z))
    (cb : ∀ z, (c z).hom ≫ p' ((CoGrothendieck.map γ).obj z) = p z ≫ eqToHom (h z))
    (cm : ∀ z j, s z j ≫ (c z).hom = eqToHom (h z) ≫ s' ((CoGrothendieck.map γ).obj z) j)
    (cn : ∀ {z w : CoGrothendieck X} (f : z ⟶ w),
      (c z).hom ≫ K'.map ((CoGrothendieck.map γ).map f) = K.map f ≫ (c w).hom) :
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := X) (G := markedCurveStack.{0} n))
      (Pseudofunctor.StrongTrans.vcomp q b)
      (Pseudofunctor.StrongTrans.vcomp γ (Pseudofunctor.StrongTrans.vcomp q' b'))) := by
  have hcb : ∀ z, (c z).hom ≫ p' ((CoGrothendieck.map γ).obj z) ≫ eqToHom (e' _) =
      p z ≫ eqToHom (e z) := fun z => by
    rw [← Category.assoc, cb, Category.assoc]
    exact congrArg (_ ≫ ·) (eqToHom_trans _ _)
  have hcm : ∀ z j, (eqToHom (e z).symm ≫ s z j) ≫ (c z).hom =
      eqToHom (e' _).symm ≫ s' ((CoGrothendieck.map γ).obj z) j := fun z j => by
    rw [Category.assoc, cm, ← Category.assoc]
    exact congrArg (· ≫ _) (eqToHom_trans _ _)
  refine nonempty_iso_of_total (q ≫ b) (γ ≫ (q' ≫ b'))
    (fun z => t z ≪≫ yoneda.mapIso (c z) ≪≫ (t' ((CoGrothendieck.map γ).obj z)).symm) ?_ ?_ ?_
  · intro z
    refine Eq.trans ?_ (tb z)
    refine Eq.trans (congrArg (_ ≫ ·) (tb' ((CoGrothendieck.map γ).obj z)).symm) ?_
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
      Iso.inv_hom_id_assoc]
    rw [← Functor.map_comp, hcb]
  · intro z i
    refine Eq.trans (Category.assoc _ _ _).symm ?_
    refine Eq.trans (congrArg (· ≫ _) (tm z i)) ?_
    refine (cancel_mono (t' ((CoGrothendieck.map γ).obj z)).hom).mp ?_
    refine Eq.trans ?_ (tm' ((CoGrothendieck.map γ).obj z) i).symm
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    rw [← Functor.map_comp, hcm]
  · intro z w f
    refine comp_iso_trans_of_squares (tn f)
      ((yoneda.map_comp _ _).symm.trans ((congrArg yoneda.map (cn f)).trans
        (yoneda.map_comp _ _))) ?_
    exact (markedCurveTotalMap_map_comp γ (q' ≫ b') f _).trans (tn' ((CoGrothendieck.map γ).map f))

/-- Composing stable maps with an embedding `j : Y ⟶ A` does not change their marked curves: the map
from the stable maps to `Y` to the stack of marked curves is the composite of the composition map and
of the same map for `A`. -/
theorem PrestableTheory.CurveModel.postcomp_curve {Y A : SmoothProjectiveComplexVariety}
    {j : Y.over ⟶ A.over} {n : ℕ} {β : H₂(Y)} {d : H₂(A)} {g : StackOver.Hom M(Y,n,β) M(A,n,d)}
    (hg : QrrFlowGRRPostcomp j g) {T : PrestableTheory Y n β} (m : T.CurveModel)
    {T' : PrestableTheory A n d} (m' : T'.CurveModel) :
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := M(Y,n,β).X.toSchPseudofunctor)
      (G := markedCurveStack.{0} n)) (Pseudofunctor.StrongTrans.vcomp T.p m.b)
      (Pseudofunctor.StrongTrans.vcomp g.left (Pseudofunctor.StrongTrans.vcomp T'.p m'.b))) := by
  obtain ⟨c, b, hb, hbase, hmark, -, hnat⟩ := (qrrFlowGRRPostcomp_iff j g).mp hg
  choose h hh using hb
  exact nonempty_iso_of_models g.left T.p m.b T'.p m'.b (stableMapCurve Y n β) (stableMapCurve A n d)
    (fun z => ((stableMapFamily Y n β).obj z).base.left) (fun z => ((stableMapFamily A n d).obj z).base.left)
    stableMapFamily_base stableMapFamily_base
    (fun z => ((stableMapFamily Y n β).obj z).fiber.of.obj.curve.toBase)
    (fun z => ((stableMapFamily A n d).obj z).fiber.of.obj.curve.toBase)
    (fun z i => ((stableMapFamily Y n β).obj z).fiber.of.obj.curve.marking i)
    (fun z i => ((stableMapFamily A n d).obj z).fiber.of.obj.curve.marking i)
    m.total m'.total m.total_base m'.total_base m.total_mark m'.total_mark m.total_map m'.total_map
    c h (fun z => (hbase z).trans (congrArg (_ ≫ ·) (hh z)))
    (fun z i => (hmark z i).trans (congrArg (· ≫ _) (hh z))) (hnat _ _)

end HodgeAtoms.Stack
