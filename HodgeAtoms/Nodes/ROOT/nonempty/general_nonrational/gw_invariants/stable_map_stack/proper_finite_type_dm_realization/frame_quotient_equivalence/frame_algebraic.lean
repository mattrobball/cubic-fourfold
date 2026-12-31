module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.groupoid
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.finite_type_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance.finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance.inverse
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance.qcqs_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_lft.smooth_atlas_equiv_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.torsor_hom
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Two torsors with equivariant maps to `P` that have sections with the same image in `P` are
isomorphic. -/
@[blueprint "HodgeAtoms.Stack.quotientStackObj_iso_of_sections"]
private theorem quotientStackObj_iso_of_sections {S0 : Scheme.{u}} {G P S : Over S0} [GrpObj G]
    [ModObj G P] [Smooth G.hom] (x y : QuotientStackObj G P S) (p : S ⟶ P)
    (l : S ⟶ x.E) (hl1 : l ≫ x.π = 𝟙 S) (hl2 : l ≫ x.eps = p)
    (m : S ⟶ y.E) (hm1 : m ≫ y.π = 𝟙 S) (hm2 : m ≫ y.eps = p) : Nonempty (x ≅ y) := by
  letI := x.act
  letI := y.act
  haveI := x.isTorsor
  haveI := y.isTorsor
  have comp_act : ∀ (z : QuotientStackObj G P S) (T T' : Over S0) (f : T' ⟶ T) (g : T ⟶ G)
      (e : T ⟶ z.E), letI := z.act
      f ≫ (lift g e ≫ γ[G, z.E]) = lift (f ≫ g) (f ≫ e) ≫ γ[G, z.E] := by
    intro z T T' f g e
    rw [comp_lift_assoc]
  have act_π : ∀ (z : QuotientStackObj G P S) (T : Over S0) (g : T ⟶ G) (e : T ⟶ z.E),
      letI := z.act
      (lift g e ≫ γ[G, z.E]) ≫ z.π = e ≫ z.π := by
    intro z T g e
    rw [Category.assoc, z.isTorsor.actOver, lift_snd_assoc]
  have mul_act : ∀ (z : QuotientStackObj G P S) (T : Over S0) (g g' : T ⟶ G) (e : T ⟶ z.E),
      letI := z.act
      lift (g * g') e ≫ γ[G, z.E] = lift g (lift g' e ≫ γ[G, z.E]) ≫ γ[G, z.E] := by
    intro z T g g' e
    letI := z.act
    exact mul_smul g g' e
  obtain ⟨g, hg, -⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G) x.π (x.π ≫ l) (𝟙 x.E)
    (by rw [Category.assoc, hl1, Category.comp_id, Category.id_comp])
  have hg' : lift g (x.π ≫ l) ≫ γ[G, x.E] = 𝟙 x.E := by simpa only [Hom.smul_def] using hg
  let v : x.E ⟶ y.E := lift g (x.π ≫ m) ≫ γ[G, y.E]
  have overT : v ≫ y.π = x.π := by
    rw [act_π, Category.assoc, hm1, Category.comp_id]
  have point : ∀ (T : Over S0) (e : T ⟶ x.E), e ≫ v = lift (e ≫ g) (e ≫ x.π ≫ m) ≫ γ[G, y.E] :=
    fun T e => comp_act y _ _ e g (x.π ≫ m)
  have gval : ∀ (T : Over S0) (e : T ⟶ x.E), lift (e ≫ g) (e ≫ x.π ≫ l) ≫ γ[G, x.E] = e := by
    intro T e
    rw [← comp_act, hg', Category.comp_id]
  have free : ∀ (T : Over S0) (a b : T ⟶ G) (e : T ⟶ x.E),
      lift a e ≫ γ[G, x.E] = lift b e ≫ γ[G, x.E] → a = b := by
    intro T a b e hab
    obtain ⟨c, -, hc⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G) x.π e (lift a e ≫ γ[G, x.E])
      (act_π x _ _ _).symm
    exact (hc a rfl).trans (hc b (by simpa only [Hom.smul_def] using hab.symm)).symm
  have equivariant : ∀ (T : Over S0) (h : T ⟶ G) (e : T ⟶ x.E),
      (lift h e ≫ γ[G, x.E]) ≫ v = lift h (e ≫ v) ≫ γ[G, y.E] := by
    intro T h e
    have hπ : (lift h e ≫ γ[G, x.E]) ≫ x.π = e ≫ x.π := act_π x _ _ _
    have hπm : (lift h e ≫ γ[G, x.E]) ≫ x.π ≫ m = e ≫ x.π ≫ m := by
      rw [← Category.assoc, hπ, Category.assoc]
    have hπl : (lift h e ≫ γ[G, x.E]) ≫ x.π ≫ l = e ≫ x.π ≫ l := by
      rw [← Category.assoc, hπ, Category.assoc]
    have hgh : (lift h e ≫ γ[G, x.E]) ≫ g = h * (e ≫ g) := by
      refine free T _ _ (e ≫ x.π ≫ l) ?_
      conv_lhs => rw [← hπl]
      rw [gval, mul_act, gval]
    rw [point, point, hgh, hπm, mul_act]
  have : IsModHom G v := by
    refine ⟨?_⟩
    have h := equivariant (G ⊗ x.E) (fst G x.E) (snd G x.E)
    rw [lift_fst_snd, Category.id_comp] at h
    rw [h]
    congr 1
  have commutes : v ≫ y.eps = x.eps := by
    have hx : ∀ (T : Over S0) (h : T ⟶ G) (e : T ⟶ x.E),
        (lift h e ≫ γ[G, x.E]) ≫ x.eps = lift h (e ≫ x.eps) ≫ γ[G, P] := by
      intro T h e
      have := x.isEquivariant
      rw [Category.assoc, IsModHom.smul_hom]
      exact lift_whiskerLeft_assoc _ _ _ _
    have hy : ∀ (T : Over S0) (h : T ⟶ G) (e : T ⟶ y.E),
        (lift h e ≫ γ[G, y.E]) ≫ y.eps = lift h (e ≫ y.eps) ≫ γ[G, P] := by
      intro T h e
      have := y.isEquivariant
      rw [Category.assoc, IsModHom.smul_hom]
      exact lift_whiskerLeft_assoc _ _ _ _
    conv_rhs => rw [← Category.id_comp x.eps, ← hg']
    rw [hx]
    change (lift g (x.π ≫ m) ≫ γ[G, y.E]) ≫ y.eps = _
    rw [hy]
    simp only [Category.assoc, hm2, hl2]
  have isIso : IsIso v := by
    refine isIso_of_torsor_hom (G := G) x.π y.π v overT fun T h e => ?_
    exact equivariant T h e
  exact ⟨(Groupoid.isoEquivHom x y).symm
    { u := v, overT := overT, isIso := isIso, equivariant := this, commutes := commutes }⟩

/-- A fibre object over `P` of the slice extension of `[P/G]` that has a section over `P` with
identity image in `P` is presented by a torsor over `P` with such a section. -/
@[blueprint "HodgeAtoms.Stack.quotientSliceFiber_present"]
private theorem quotientSliceFiber_present {S0 : Scheme.{u}} {G P : Over S0} [GrpObj G]
    [ModObj G P] [Smooth G.hom] (a : (totalProj (quotientSlice G P)).Fiber P.left)
    (σ : P.left ⟶ a.1.fiber.E.left)
    (h1 : σ ≫ (a.1.fiber.π.left ≫ eqToHom a.2) = 𝟙 P.left)
    (h2 : σ ≫ a.1.fiber.eps.left = 𝟙 P.left) :
    ∃ (y : QuotientStackObj G P P) (s : P ⟶ y.E),
      a = SliceExtension.mk P.hom y ∧ s ≫ y.π = 𝟙 P ∧ s ≫ y.eps = 𝟙 P := by
  obtain ⟨⟨⟨l, ⟨⟨⟩⟩, hom⟩, y⟩, hb⟩ := a
  change l = P.left at hb
  subst hb
  have hπ : σ ≫ y.π.left = 𝟙 P.left := by
    simpa using h1
  have hhom : hom = P.hom := by
    have e1 : y.π.left ≫ hom = y.E.hom := Over.w y.π
    have e2 : y.eps.left ≫ P.hom = y.E.hom := Over.w y.eps
    calc hom = (σ ≫ y.π.left) ≫ hom := by
          rw [hπ]
          exact (Category.id_comp _).symm
      _ = (σ ≫ y.eps.left) ≫ P.hom := by rw [Category.assoc, Category.assoc, e1, e2]
      _ = P.hom := by
          rw [h2]
          exact Category.id_comp _
  subst hhom
  exact ⟨y, Over.homMk σ (by
      change σ ≫ y.E.hom = P.hom
      rw [← Over.w y.eps, ← Category.assoc, h2, Category.id_comp]),
    rfl, Over.OverMorphism.ext hπ, Over.OverMorphism.ext h2⟩

/-- A stack on the slice that is equivalent to `[P/G]` is, on all schemes, an algebraic stack of
finite type with quasi-compact and quasi-separated diagonal, with atlas `P`: the value of the atlas
at a point is the object whose torsor has a section through that point. -/
@[blueprint "HodgeAtoms.Stack.algebraic_of_equivalence_quotientSlice"]
theorem algebraic_of_equivalence_quotientSlice {S0 : Scheme.{u}} [QuasiSeparatedSpace S0]
    (G P : Over S0) [GrpObj G] [IsAffineHom G.hom] [Smooth G.hom] [LocallyOfFiniteType G.hom]
    [QuasiCompact G.hom] [ModObj G P] [LocallyOfFiniteType P.hom] [QuasiCompact P.hom]
    [QuasiSeparated P.hom]
    (F : LocallyDiscrete (Over S0)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hG : ∀ U : (Over S0)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hF : F.IsStack (Scheme.fppfTopology.over S0))
    (Θ : F.StrongTrans (quotientSlice G P))
    (hΘ : ∀ T : Over S0, (Θ.app ⟨op T⟩).toFunctor.IsEquivalence) :
    let X := StackOver.ofSlice F hG hF
    IsAlgebraicStack X.X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X ∧
      dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal X.X ∧
      ∃ (A : SmoothAtlas X.X.toSchPseudofunctor) (i : A.U ≅ P.left),
        ∀ (T : Scheme.{u}) (t : T ⟶ A.U),
          let S := Over.mk ((t ≫ i.hom) ≫ P.hom)
          let p : S ⟶ P := Over.homMk (t ≫ i.hom)
          ∀ ξ : F.obj ⟨op S⟩,
            (∃ l : S ⟶ ((Θ.app ⟨op S⟩).toFunctor.obj ξ).E,
              l ≫ ((Θ.app ⟨op S⟩).toFunctor.obj ξ).π = 𝟙 S ∧
              l ≫ ((Θ.app ⟨op S⟩).toFunctor.obj ξ).eps = p) →
            Nonempty ((A.map.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk t)) ≅
              SliceExtension.mk (F := F) S.hom ξ) := by
  intro X
  have hQ : ∀ U : (Over S0)ᵒᵖ, IsGroupoid ((quotientSlice G P).obj ⟨U⟩) :=
    fun U => inferInstanceAs (IsGroupoid (QuotientStackObj G P U.unop))
  let Y := StackOver.ofSlice (quotientSlice G P) hQ (quotientSlice_isStack G P)
  let m : StackOver.Hom X Y := StackOver.ofSliceMap hG hQ hF (quotientSlice_isStack G P) Θ
  have hm : m.left.IsFiberwiseEquiv :=
    StackOver.ofSliceMap_isFiberwiseEquiv hG hQ hF (quotientSlice_isStack G P) Θ hΘ
  obtain ⟨m', hm'⟩ := equivalence_invariance_inverse m hm
  let Φ : X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := CategoryTheory.Over.Hom.left m
  have : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (Φ.app a).toFunctor.IsEquivalence :=
    fun ⟨⟨T⟩⟩ => (StackInGroupoids.Hom.isFiberwiseEquiv_iff m.left).mp hm T
  let e := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence Φ
  refine ⟨(isArtinStack_equivalence_invariant e).mpr (quotientStackByGroupScheme_isArtin G P),
    equivalence_invariance_finite_type m' hm' (quotientStackByGroupScheme_finiteType G P),
    equivalence_invariance_qcqs_diagonal m'.left hm'
      (quotientStackByGroupScheme_qcqsDiagonal G P), ?_⟩
  let A₀ : SmoothAtlas Y.X.toSchPseudofunctor :=
    ⟨P.left, quotientAtlasMap G P, (quotientAtlasMap_isRepresentable G P).1,
      (quotientAtlasMap_isRepresentable G P).2⟩
  have hA := smoothAtlas_equiv_transport e.symm A₀
  refine ⟨⟨P.left, A₀.map ≫ e.symm.hom, hA.1, hA.2⟩, Iso.refl _, ?_⟩
  intro T t S p ξ ⟨l, hl1, hl2⟩
  -- the value of the atlas of `[P/G]` at the point
  have htt : t ≫ (Iso.refl P.left).hom = t := Category.comp_id t
  obtain ⟨σ, hσ1, hσ2⟩ := quotientAtlasMap_section G P
  obtain ⟨y, s, ha, hs1, hs2⟩ := quotientSliceFiber_present _ σ hσ1 hσ2
  have hbase : (((quotientAtlasMap G P).app ⟨op T⟩).toFunctor.obj
      (ULift.up (Discrete.mk t)) : (totalProj (quotientSlice G P)).Fiber T) =
      (((quotientAtlasMap G P).app ⟨op T⟩).toFunctor.obj
        (ULift.up (Discrete.mk (t ≫ 𝟙 P.left)))) := by
    rw [Category.comp_id]
  have nat : Nonempty ((((quotientAtlasMap G P).app ⟨op T⟩).toFunctor.obj
        (ULift.up (Discrete.mk (t ≫ 𝟙 P.left))) : (totalProj (quotientSlice G P)).Fiber T) ≅
      ((sliceExtension (quotientSlice G P)).map t.op.toLoc).toFunctor.obj
        (((quotientAtlasMap G P).app ⟨op P.left⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 P.left))))) :=
    ⟨(Cat.Hom.toNatIso ((quotientAtlasMap G P).naturality t.op.toLoc)).app
      (ULift.up (Discrete.mk (𝟙 P.left)))⟩
  obtain ⟨nat⟩ := nat
  rw [ha, sliceExtension_map_obj] at nat
  have hS : S.hom = t ≫ P.hom := congrArg (· ≫ P.hom) htt
  have hpl : p.left = t := htt
  have hpull : (SliceExtension.pull t).obj (SliceExtension.mk (F := quotientSlice G P) P.hom y) =
      SliceExtension.mk S.hom (((quotientSlice G P).map p.op.toLoc).toFunctor.obj y) := by
    rw [← hpl]
    exact (pullObj_mk (F := quotientSlice G P) (Y := S) (w₁ := P.hom) p y).symm
  -- the two torsors over `S` have sections through `p`
  have hsec : p ≫ s ≫ y.π = 𝟙 S ≫ p := by
    rw [hs1, Category.comp_id, Category.id_comp]
  have iso : Nonempty (QuotientStack.pullbackObj p y ≅ (Θ.app ⟨op S⟩).toFunctor.obj ξ) := by
    refine quotientStackObj_iso_of_sections _ _ p
      (pullback.lift (p ≫ s) (𝟙 S) (by rw [Category.assoc]; exact hsec)) ?_ ?_ l hl1 hl2
    · exact pullback.lift_snd _ _ _
    · change pullback.lift (p ≫ s) (𝟙 S) _ ≫ pullback.fst y.π p ≫ y.eps = p
      rw [← Category.assoc, pullback.lift_fst, Category.assoc, hs2, Category.comp_id]
  obtain ⟨iso⟩ := iso
  let j : SliceExtension.mk (F := quotientSlice G P) S.hom
        ((Θ.app ⟨op S⟩).toFunctor.obj ξ) ≅
      (((quotientAtlasMap G P).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk t)) :
        (totalProj (quotientSlice G P)).Fiber T) :=
    (inclFibre (F := quotientSlice G P) T S.hom).mapIso iso.symm ≪≫ eqToIso hpull.symm ≪≫
      nat.symm ≪≫ eqToIso hbase.symm
  have hmk : (Φ.app ⟨op T⟩).toFunctor.obj (SliceExtension.mk (F := F) S.hom ξ) =
      SliceExtension.mk S.hom ((Θ.app ⟨op S⟩).toFunctor.obj ξ) :=
    StackOver.ofSliceMap_app_mk hG hQ hF (quotientSlice_isStack G P) Θ S.hom ξ
  have : (Φ.app ⟨op T⟩).toFunctor.IsEquivalence := this _
  exact ⟨((Φ.app ⟨op T⟩).toFunctor.asEquivalence.unitIso.app
      (SliceExtension.mk (F := F) S.hom ξ) ≪≫
    (Φ.app ⟨op T⟩).toFunctor.inv.mapIso (eqToIso hmk ≪≫ j)).symm⟩

end HodgeAtoms.Stack
