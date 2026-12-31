module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.frames
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_projection_map
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)

/-- An open complement whose category of objects has a terminal object is represented by a scheme. -/
theorem exists_schemeOpen_of_terminal {Y : StackOver S₀} (Z : ClosedSubstack Y.X)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck)
    (hx : (Z.openComplementObjects Y.X).prop ⟨op x.base⟩ x.fiber)
    (ht : ∀ y : Y.X.toSchPseudofunctor.CoGrothendieck,
      (Z.openComplementObjects Y.X).prop ⟨op y.base⟩ y.fiber → ∃! _ : y ⟶ x, True) :
    ∃ (U : Over S₀) (e : StackOver.Hom (schemeOverStack U) (Z.openComplement Y).1),
      e.left.IsFiberwiseEquiv := by
  let A := (Z.openComplement Y).1
  let z : A.X.toSchPseudofunctor.obj ⟨op x.base⟩ := ⟨x.fiber, hx⟩
  let p : StackInGroupoids.Hom (schemeStack x.base) A.X :=
    pointTrans A.X.toSchPseudofunctor x.base z
  obtain ⟨q, hq⟩ := exists_schemeStackMap_eq_vcomp A.toBase p
  refine ⟨Over.mk q, CategoryTheory.Over.homMk p hq.symm, ?_⟩
  change StackInGroupoids.Hom.IsFiberwiseEquiv p
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro T
  let G := (p.app ⟨op T⟩).toFunctor
  let X := Y.X.toSchPseudofunctor
  have uniq (y : A.X.toSchPseudofunctor.obj ⟨op T⟩)
      (u v : (show X.CoGrothendieck from ⟨T, y.obj⟩) ⟶ x) : u = v :=
    (ht ⟨T, y.obj⟩ y.property).unique trivial trivial
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro a b f g _
    exact Subsingleton.elim (α := a.down ⟶ b.down) f g
  · rintro ⟨⟨f⟩⟩ ⟨⟨g⟩⟩ k
    let a : (schemeStack x.base).toSchPseudofunctor.obj ⟨op T⟩ := ⟨⟨f⟩⟩
    have eq := uniq (G.obj a) ⟨f, 𝟙 _⟩ ⟨g, k.hom⟩
    have hfg : f = g := congrArg Pseudofunctor.CoGrothendieck.Hom.base eq
    subst g
    refine ⟨𝟙 _, ?_⟩
    rw [CategoryTheory.Functor.map_id]
    apply ObjectProperty.hom_ext
    have h := Pseudofunctor.CoGrothendieck.Hom.congr eq
    rw [eqToHom_refl, Category.comp_id] at h
    exact h
  · intro y
    obtain ⟨u, -, -⟩ := ht ⟨T, y.obj⟩ y.property
    let a : (schemeStack x.base).toSchPseudofunctor.obj ⟨op T⟩ := ⟨⟨u.base⟩⟩
    let f : y ⟶ G.obj a := ⟨u.fiber⟩
    have : IsGroupoid (A.X.toSchPseudofunctor.obj ⟨op T⟩) := A.X.isGroupoid T
    exact ⟨a, ⟨(asIso f).symm⟩⟩

end HodgeAtoms.Stack
