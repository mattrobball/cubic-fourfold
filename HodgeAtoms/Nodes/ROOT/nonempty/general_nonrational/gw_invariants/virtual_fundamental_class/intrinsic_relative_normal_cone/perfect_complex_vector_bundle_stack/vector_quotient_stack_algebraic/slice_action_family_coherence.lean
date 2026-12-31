module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_family_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_family_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_family_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_family_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_composite

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

/-- The coherence conditions satisfied by the unit, zero and multiplication comparisons of a
scalar family and by the comparisons of its values at scalar sections. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_family_coherence.ScalarFamilyCoherence"]
structure ScalarFamilyCoherence
    (F G : SchPseudofunctor.{0})
    (α σ : F ⟶ G) (w : G ⟶ G)
    (sec : ∀ (T : Scheme.{0}), Γ(T, ⊤) → G.obj ⟨op T⟩ ⥤ F.obj ⟨op T⟩)
    (rs : ∀ {R T : Scheme.{0}} (f : R ⟶ T) (s : Γ(T, ⊤)),
      (G.map f.op.toLoc).toFunctor ⋙ sec R (f.appTop s) ⟶
        sec T s ⋙ (F.map f.op.toLoc).toFunctor)
    (c : ∀ d : F.CoGrothendieck, Γ(d.base, ⊤))
    (m : ∀ z : G.CoGrothendieck, Γ(z.base, ⊤) → G.obj ⟨op z.base⟩)
    (η : ∀ d : F.CoGrothendieck, (α.app ⟨op d.base⟩).toFunctor.obj d.fiber ≅
      m ((CategoryTheory.Pseudofunctor.CoGrothendieck.map σ).obj d) (c d))
    (u : ∀ z : G.CoGrothendieck,
      z ⟶ (⟨z.base, m z 1⟩ : G.CoGrothendieck))
    (o : ∀ z : G.CoGrothendieck,
      (⟨z.base, m z 0⟩ : G.CoGrothendieck) ⟶
        ⟨z.base, (w.app ⟨op z.base⟩).toFunctor.obj z.fiber⟩)
    (μ : ∀ (z : G.CoGrothendieck) (s t : Γ(z.base, ⊤)),
      (⟨z.base, m z (s * t)⟩ : G.CoGrothendieck) ⟶
        ⟨z.base, m ⟨z.base, m z t⟩ s⟩)
    (unitIso : ∀ T : Scheme.{0}, 𝟭 (G.obj ⟨op T⟩) ≅ sec T 1 ⋙ (α.app ⟨op T⟩).toFunctor)
      (zeroIso : ∀ T : Scheme.{0},
        sec T 0 ⋙ (α.app ⟨op T⟩).toFunctor ≅ (w.app ⟨op T⟩).toFunctor)
      (assocIso : ∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)),
        sec T (s * t) ⋙ (α.app ⟨op T⟩).toFunctor ≅
          (sec T t ⋙ (α.app ⟨op T⟩).toFunctor) ⋙ (sec T s ⋙ (α.app ⟨op T⟩).toFunctor))
      (θ : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : G.obj ⟨op T⟩),
        (α.app ⟨op T⟩).toFunctor.obj ((sec T s).obj z) ≅ m ⟨T, z⟩ s) :
    Prop where
  outer : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z),
        (assocIso T 1 s).hom.app z ≫
            (unitIso T).inv.app ((sec T s ⋙ (α.app ⟨op T⟩).toFunctor).obj z) =
          eqToHom (congrArg (fun c => (sec T c ⋙ (α.app ⟨op T⟩).toFunctor).obj z) (one_mul s))
  inner : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z),
        (assocIso T s 1).hom.app z ≫
            (sec T s ⋙ (α.app ⟨op T⟩).toFunctor).map ((unitIso T).inv.app z) =
          eqToHom (congrArg (fun c => (sec T c ⋙ (α.app ⟨op T⟩).toFunctor).obj z) (mul_one s))
  pentagon : ∀ T : Scheme.{0},
        actionFunctorPentagon (fun s => sec T s ⋙ (α.app ⟨op T⟩).toFunctor) (assocIso T)
  unit_restrict : ∀ {R T : Scheme.{0}} (f : R ⟶ T) (z : G.obj ⟨op T⟩),
        (unitIso R).hom.app ((G.map f.op.toLoc).toFunctor.obj z) ≫
            eqToHom (congrArg (fun c => (sec R c ⋙ (α.app ⟨op R⟩).toFunctor).obj
              ((G.map f.op.toLoc).toFunctor.obj z)) (map_one f.appTop.hom).symm) ≫
            ((α.app ⟨op R⟩).toFunctor.map ((rs f 1).app z) ≫
              (α.naturality f.op.toLoc).hom.toNatTrans.app ((sec T 1).obj z)) =
          (G.map f.op.toLoc).toFunctor.map ((unitIso T).hom.app z)
  zero_restrict : ∀ {R T : Scheme.{0}} (f : R ⟶ T) (z : G.obj ⟨op T⟩),
        eqToHom (congrArg (fun c => (sec R c ⋙ (α.app ⟨op R⟩).toFunctor).obj
              ((G.map f.op.toLoc).toFunctor.obj z)) (map_zero f.appTop.hom).symm) ≫
            ((α.app ⟨op R⟩).toFunctor.map ((rs f 0).app z) ≫
              (α.naturality f.op.toLoc).hom.toNatTrans.app ((sec T 0).obj z)) ≫
            (G.map f.op.toLoc).toFunctor.map ((zeroIso T).hom.app z) =
          (zeroIso R).hom.app ((G.map f.op.toLoc).toFunctor.obj z) ≫
            (w.naturality f.op.toLoc).hom.toNatTrans.app z
  mul_restrict : ∀ {R T : Scheme.{0}} (f : R ⟶ T) (s t : Γ(T, ⊤)) (z : G.obj ⟨op T⟩),
        (assocIso R (f.appTop s) (f.appTop t)).hom.app ((G.map f.op.toLoc).toFunctor.obj z) ≫
            (sec R (f.appTop s) ⋙ (α.app ⟨op R⟩).toFunctor).map
              ((α.app ⟨op R⟩).toFunctor.map ((rs f t).app z) ≫
                (α.naturality f.op.toLoc).hom.toNatTrans.app ((sec T t).obj z)) ≫
            ((α.app ⟨op R⟩).toFunctor.map
                ((rs f s).app ((sec T t ⋙ (α.app ⟨op T⟩).toFunctor).obj z)) ≫
              (α.naturality f.op.toLoc).hom.toNatTrans.app
                ((sec T s).obj ((sec T t ⋙ (α.app ⟨op T⟩).toFunctor).obj z))) =
          eqToHom (congrArg (fun c => (sec R c ⋙ (α.app ⟨op R⟩).toFunctor).obj
              ((G.map f.op.toLoc).toFunctor.obj z)) (map_mul f.appTop.hom s t).symm) ≫
            ((α.app ⟨op R⟩).toFunctor.map ((rs f (s * t)).app z) ≫
              (α.naturality f.op.toLoc).hom.toNatTrans.app ((sec T (s * t)).obj z)) ≫
            (G.map f.op.toLoc).toFunctor.map ((assocIso T s t).hom.app z)
  section_spec : ∀ T s z, ∃ e, (θ T s z).hom = (η ⟨T, (sec T s).obj z⟩).hom ≫ eqToHom e
  unit_formula : ∀ (T : Scheme.{0}) (z),
        (ι G T).map ((unitIso T).hom.app z ≫ (θ T 1 z).hom) = u ⟨T, z⟩
  zero_formula : ∀ (T : Scheme.{0}) (z),
        (ι G T).map ((zeroIso T).hom.app z) = (ι G T).map (θ T 0 z).hom ≫ o ⟨T, z⟩
  assoc_formula : ∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)) (z),
        (ι G T).map ((assocIso T s t).hom.app z ≫
            (sec T s ⋙ (α.app ⟨op T⟩).toFunctor).map (θ T t z).hom ≫
            (θ T s (m ⟨T, z⟩ t)).hom) =
          (ι G T).map (θ T (s * t) z).hom ≫ μ ⟨T, z⟩ s t

/-- The unit, zero and multiplication comparisons of a map of stacks given by a scalar family, with
their coherence identities, over arbitrary stacks and sections. -/
theorem exists_coherentFamily_of_scalarFamily
    (F G : SchPseudofunctor.{0}) (α σ : F ⟶ G) (w : G ⟶ G)
    (hG : ∀ T : Scheme.{0}, IsGroupoid (G.obj ⟨op T⟩))
    (sec : ∀ (T : Scheme.{0}), Γ(T, ⊤) → G.obj ⟨op T⟩ ⥤ F.obj ⟨op T⟩)
    (rs : ∀ {R T : Scheme.{0}} (f : R ⟶ T) (s : Γ(T, ⊤)),
      (G.map f.op.toLoc).toFunctor ⋙ sec R (f.appTop s) ⟶
        sec T s ⋙ (F.map f.op.toLoc).toFunctor)
    (c : ∀ d : F.CoGrothendieck, Γ(d.base, ⊤))
    (m : ∀ z : G.CoGrothendieck, Γ(z.base, ⊤) → G.obj ⟨op z.base⟩)
    (M : ∀ {z' z : G.CoGrothendieck} (k : z' ⟶ z) (s : Γ(z.base, ⊤))
      (s' : Γ(z'.base, ⊤)), k.base.appTop s = s' →
      ((⟨z'.base, m z' s'⟩ : G.CoGrothendieck) ⟶ ⟨z.base, m z s⟩))
    (M_base : ∀ {z' z : G.CoGrothendieck} (k : z' ⟶ z) (s s') (hs), (M k s s' hs).base = k.base)
    (M_comp : ∀ {z'' z' z : G.CoGrothendieck} (k : z'' ⟶ z') (l : z' ⟶ z)
      (s : Γ(z.base, ⊤)) (s' : Γ(z'.base, ⊤)) (s'' : Γ(z''.base, ⊤))
      (h1 : k.base.appTop s' = s'') (h2 : l.base.appTop s = s')
      (h3 : (k ≫ l).base.appTop s = s''),
      M (k ≫ l) s s'' h3 = M k s' s'' h1 ≫ M l s s' h2)
    (η : ∀ d : F.CoGrothendieck, (α.app ⟨op d.base⟩).toFunctor.obj d.fiber ≅
      m ((CategoryTheory.Pseudofunctor.CoGrothendieck.map σ).obj d) (c d))
    (ηnat : ∀ {d' d : F.CoGrothendieck} (k : d' ⟶ d)
      (hk : ((CategoryTheory.Pseudofunctor.CoGrothendieck.map σ).map k).base.appTop (c d) = c d'),
      (CategoryTheory.Pseudofunctor.CoGrothendieck.map α).map k ≫ (ι G d.base).map (η d).hom =
        (ι G d'.base).map (η d').hom ≫
          M ((CategoryTheory.Pseudofunctor.CoGrothendieck.map σ).map k) (c d) (c d') hk)
    (hobj : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : G.obj ⟨op T⟩),
      (σ.app ⟨op T⟩).toFunctor.obj ((sec T s).obj z) = z)
    (hc : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : G.obj ⟨op T⟩), c ⟨T, (sec T s).obj z⟩ = s)
    (hmap : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) {z z' : G.obj ⟨op T⟩} (f : z ⟶ z'),
      (σ.app ⟨op T⟩).toFunctor.map ((sec T s).map f) =
        eqToHom (hobj T s z) ≫ f ≫ eqToHom (hobj T s z').symm)
    (hrs : ∀ {R T : Scheme.{0}} (f : R ⟶ T) (s : Γ(T, ⊤)) (z : G.obj ⟨op T⟩),
      (σ.app ⟨op R⟩).toFunctor.map ((rs f s).app z) ≫
          (σ.naturality f.op.toLoc).hom.toNatTrans.app ((sec T s).obj z) =
        eqToHom (hobj R (f.appTop s) ((G.map f.op.toLoc).toFunctor.obj z)) ≫
          (G.map f.op.toLoc).toFunctor.map (eqToHom (hobj T s z).symm))
    (u : ∀ z : G.CoGrothendieck,
      z ⟶ (⟨z.base, m z 1⟩ : G.CoGrothendieck))
    (u_base : ∀ z, (u z).base = 𝟙 z.base)
    (u_nat : ∀ {z' z : G.CoGrothendieck} (k : z' ⟶ z)
      (hs : k.base.appTop (1 : Γ(z.base, ⊤)) = 1), k ≫ u z = u z' ≫ M k 1 1 hs)
    (o : ∀ z : G.CoGrothendieck,
      (⟨z.base, m z 0⟩ : G.CoGrothendieck) ⟶
        ⟨z.base, (w.app ⟨op z.base⟩).toFunctor.obj z.fiber⟩)
    (o_base : ∀ z, (o z).base = 𝟙 z.base)
    (o_nat : ∀ {z' z : G.CoGrothendieck} (k : z' ⟶ z)
      (hs : k.base.appTop (0 : Γ(z.base, ⊤)) = 0),
      M k 0 0 hs ≫ o z = o z' ≫ (CategoryTheory.Pseudofunctor.CoGrothendieck.map w).map k)
    (μ : ∀ (z : G.CoGrothendieck) (s t : Γ(z.base, ⊤)),
      (⟨z.base, m z (s * t)⟩ : G.CoGrothendieck) ⟶
        ⟨z.base, m ⟨z.base, m z t⟩ s⟩)
    (μ_base : ∀ z s t, (μ z s t).base = 𝟙 z.base)
    (μ_nat : ∀ {z' z : G.CoGrothendieck} (k : z' ⟶ z)
      (s t : Γ(z.base, ⊤)) (s' t' : Γ(z'.base, ⊤)) (_ : k.base.appTop s = s')
      (ht : k.base.appTop t = t') (hst : k.base.appTop (s * t) = s' * t')
      (hs' : (M k t t' ht).base.appTop s = s'),
      M k (s * t) (s' * t') hst ≫ μ z s t = μ z' s' t' ≫ M (M k t t' ht) s s' hs')
    (outer : ∀ (z : G.CoGrothendieck) (s : Γ(z.base, ⊤))
      (e : (⟨z.base, m z (1 * s)⟩ : G.CoGrothendieck) = ⟨z.base, m z s⟩),
      μ z 1 s = eqToHom e ≫ u ⟨z.base, m z s⟩)
    (inner : ∀ (z : G.CoGrothendieck) (s : Γ(z.base, ⊤))
      (e : (⟨z.base, m z (s * 1)⟩ : G.CoGrothendieck) = ⟨z.base, m z s⟩)
      (h' : (u z).base.appTop s = s),
      μ z s 1 = eqToHom e ≫ M (u z) s s h')
    (pent : ∀ (z : G.CoGrothendieck) (r s t : Γ(z.base, ⊤))
      (e : (⟨z.base, m z (r * (s * t))⟩ : G.CoGrothendieck) =
        ⟨z.base, m z (r * s * t)⟩)
      (h' : (μ z s t).base.appTop r = r),
      μ z r (s * t) ≫ M (μ z s t) r r h' =
        eqToHom e ≫ μ z (r * s) t ≫ μ ⟨z.base, m z t⟩ r s) :
    ∃ (unitIso : ∀ T : Scheme.{0}, 𝟭 (G.obj ⟨op T⟩) ≅ sec T 1 ⋙ (α.app ⟨op T⟩).toFunctor)
      (zeroIso : ∀ T : Scheme.{0},
        sec T 0 ⋙ (α.app ⟨op T⟩).toFunctor ≅ (w.app ⟨op T⟩).toFunctor)
      (assocIso : ∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)),
        sec T (s * t) ⋙ (α.app ⟨op T⟩).toFunctor ≅
          (sec T t ⋙ (α.app ⟨op T⟩).toFunctor) ⋙ (sec T s ⋙ (α.app ⟨op T⟩).toFunctor))
      (θ : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : G.obj ⟨op T⟩),
        (α.app ⟨op T⟩).toFunctor.obj ((sec T s).obj z) ≅ m ⟨T, z⟩ s),
      ScalarFamilyCoherence F G α σ w sec @rs c m η u o μ unitIso zeroIso assocIso θ := by
  obtain ⟨mF, mres, mFs, mress, mnat⟩ := exists_fibreMaps_of_scalarFamily G m @M @M_base @M_comp
  obtain ⟨θ, θspec, θnat, θres⟩ := exists_sectionComparison_of_scalarFamily F G α σ sec @rs c m @M
    mF @mFs @mres @mress η @ηnat hobj hc @hmap @hrs
  obtain ⟨uF, oF, uFs, oFs, uF_nat, oF_nat, ures, zres⟩ :=
    exists_unitZeroMaps_of_scalarFamily G w m @M mF @mFs @mres @mress u u_base @u_nat o o_base
      @o_nat
  obtain ⟨μF, μFs, μF_nat, outerF, innerF, pentF, μres⟩ :=
    exists_mulMaps_of_scalarFamily G m @M @M_base @M_comp mF @mFs @mres @mress u u_base uF uFs μ
      μ_base @μ_nat outer inner pent
  have cmp := fun T : Scheme.{0} =>
    have := hG T
    exists_comparisons_of_composite (sec T) (α.app ⟨op T⟩).toFunctor
      (fun x s => m ⟨T, x⟩ s) (θ T)
      (fun s x y f => mF T s x y f) (fun s x y f => θnat T s f) 0 (w.app ⟨op T⟩).toFunctor
      (oF T) (fun x y f => oF_nat T f) (uF T) (fun x y f => uF_nat T f) (μF T)
      (fun s t x y f => μF_nat T s t f) (outerF T) (innerF T) (pentF T)
  choose unitIso zeroIso assocIso unit_spec zero_spec assoc_spec outerT innerT pentT using cmp
  have mres_cast : ∀ {R T : Scheme.{0}} (f : R ⟶ T) (s : Γ(T, ⊤)) (a b : Γ(R, ⊤)) (eab : a = b)
      (ea : f.appTop s = a) (eb : f.appTop s = b) (z : G.obj ⟨op T⟩),
      eqToHom (by rw [eab]) ≫ mres f s b eb z = mres f s a ea z := by
    intro R T f s a b eab ea eb z
    subst eab
    simp
  have res := fun {R T : Scheme.{0}} (f : R ⟶ T) =>
    have := hG R
    comparisons_restrict_of_composite (R := Γ(T, ⊤)) (R' := Γ(R, ⊤))
      (G.map f.op.toLoc).toFunctor (fun s => f.appTop s) (map_one f.appTop.hom)
      (fun s t => map_mul f.appTop.hom s t) (sec T) (α.app ⟨op T⟩).toFunctor (sec R)
      (α.app ⟨op R⟩).toFunctor (F.map f.op.toLoc).toFunctor
      (fun s => rs f s) (α.naturality f.op.toLoc).hom.toNatTrans
      (fun x s => m ⟨T, x⟩ s) (fun y s => m ⟨R, y⟩ s) (θ T) (θ R)
      (fun s x y g => mF T s x y g) (fun s x y g => mF R s x y g) (fun s x y g => θnat T s g)
      (fun s x y g => θnat R s g) (fun s x => mres f s (f.appTop s) rfl x)
      (fun s x => θres f s x) (fun s x y g => mnat f s (f.appTop s) rfl g)
  refine ⟨unitIso, zeroIso, assocIso, θ, ⟨outerT, innerT, pentT, ?_, ?_, ?_, θspec, ?_, ?_, ?_⟩⟩
  · intro R T f z
    refine (res f).1 (uF T) (uF R) (unitIso T).hom (unitIso R).hom (unit_spec T) (unit_spec R)
      (fun x => ?_) z
    have h1 : f.appTop (1 : Γ(T, ⊤)) = 1 := map_one f.appTop.hom
    exact (congrArg (fun q => _ ≫ q)
      (mres_cast f 1 1 (f.appTop 1) h1.symm h1 rfl x)).trans (ures f h1 x)
  · intro R T f z
    have h0 : f.appTop (0 : Γ(T, ⊤)) = 0 := map_zero f.appTop.hom
    refine (res f).2.1 0 0 h0 (w.app ⟨op T⟩).toFunctor (w.app ⟨op R⟩).toFunctor (oF T) (oF R)
      (zeroIso T).hom (zeroIso R).hom (zero_spec T) (zero_spec R)
      (fun x => (w.naturality f.op.toLoc).hom.toNatTrans.app x) (fun x => ?_) z
    rw [← mres_cast f 0 (f.appTop 0) 0 h0 rfl h0 x, Category.assoc, zres f h0 x]
  · intro R T f s t z
    have := hG T
    refine (res f).2.2 (μF T) (μF R) (fun s t => (assocIso T s t).hom)
      (fun s t => (assocIso R s t).hom) (assoc_spec T) (assoc_spec R) (fun s t x => ?_) s t z
    have hm : f.appTop (s * t) = f.appTop s * f.appTop t := map_mul f.appTop.hom s t
    rw [← mres_cast f (s * t) (f.appTop (s * t)) (f.appTop s * f.appTop t) hm rfl hm x,
      Category.assoc, μres f s t (f.appTop s) (f.appTop t) rfl rfl hm x]
  · intro T z
    exact (congrArg (ι G T).map (unit_spec T z)).trans (uFs T z)
  · intro T z
    refine Eq.trans ?_ (congrArg (fun q => _ ≫ q) (oFs T z))
    refine Eq.trans ?_ (CategoryTheory.Functor.map_comp (ι G T) _ _)
    exact congrArg (ι G T).map (zero_spec T z)
  · intro T s t z
    refine Eq.trans ?_ (congrArg (fun q => _ ≫ q) (μFs T s t z))
    refine Eq.trans ?_ (CategoryTheory.Functor.map_comp (ι G T) _ _)
    exact congrArg (ι G T).map (assoc_spec T s t z)

end HodgeAtoms.Stack
