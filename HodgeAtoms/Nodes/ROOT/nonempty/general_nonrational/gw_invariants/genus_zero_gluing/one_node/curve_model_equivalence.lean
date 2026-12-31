module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.ambient
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance] strongTransCategory
set_option backward.isDefEq.respectTransparency false

/-- A map between the curve stacks of two curve-stack models over `Spec ℂ`, compatible with the
classifying maps to the universal curve and with the projections to the bases, is a fibrewise
equivalence: both models are products over a scheme, and the two product equivalences transfer
along the map. -/
theorem fiberwiseEquiv_of_curveStackModels {n : ℕ} {B C B' C' : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    {q' : StackInGroupoids.Hom C' B'} {s' : StackInGroupoids.Hom B' (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (m' : CurveStackModel n q' s')
    (a' : StackInGroupoids.Hom B B') (t : StackInGroupoids.Hom C C')
    (η : t.vcomp m'.c ≅ m.c) (eps : t.vcomp q' ≅ q.vcomp a')
    (ha_s : Nonempty (a'.vcomp s' ≅ s)) :
    t.IsFiberwiseEquiv := by
  obtain ⟨ha_s⟩ := ha_s
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro Tt
  have hA := m.curve_equiv ⟨op Tt⟩
  have hB := m'.curve_equiv ⟨op Tt⟩
  haveI := hA
  haveI := hB
  have eps2 : t.vcomp (q'.vcomp s') ≅ q.vcomp s :=
    (Bicategory.associator (B := SchPseudofunctor.{0}) t q' s').symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) eps s' ≪≫
    Bicategory.associator (B := SchPseudofunctor.{0}) q a' s' ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q ha_s
  have e1 : (t.app ⟨op Tt⟩).toFunctor ⋙ (m'.c.app ⟨op Tt⟩).toFunctor ≅
      (m.c.app ⟨op Tt⟩).toFunctor :=
    Cat.Hom.toNatIso (show (t.vcomp m'.c).app ⟨op Tt⟩ ≅ (m.c.app ⟨op Tt⟩) from
      { hom := η.hom.as.app ⟨op Tt⟩, inv := η.inv.as.app ⟨op Tt⟩
        hom_inv_id := congrArg (fun r => r.as.app ⟨op Tt⟩) η.hom_inv_id
        inv_hom_id := congrArg (fun r => r.as.app ⟨op Tt⟩) η.inv_hom_id })
  have e2 : (t.app ⟨op Tt⟩).toFunctor ⋙ ((q'.vcomp s').app ⟨op Tt⟩).toFunctor ≅
      ((q.vcomp s).app ⟨op Tt⟩).toFunctor :=
    Cat.Hom.toNatIso (show (t.vcomp (q'.vcomp s')).app ⟨op Tt⟩ ≅
        ((q.vcomp s).app ⟨op Tt⟩) from
      { hom := eps2.hom.as.app ⟨op Tt⟩, inv := eps2.inv.as.app ⟨op Tt⟩
        hom_inv_id := congrArg (fun r => r.as.app ⟨op Tt⟩) eps2.hom_inv_id
        inv_hom_id := congrArg (fun r => r.as.app ⟨op Tt⟩) eps2.inv_hom_id })
  have hinv1 : ∀ Z, (e1.hom.app Z) ≫ (e1.inv.app Z) = 𝟙 _ := fun Z => by
    have h := congrArg (fun α : ((t.app ⟨op Tt⟩).toFunctor ⋙
        (m'.c.app ⟨op Tt⟩).toFunctor) ⟶ ((t.app ⟨op Tt⟩).toFunctor ⋙
        (m'.c.app ⟨op Tt⟩).toFunctor) => α.app Z) e1.hom_inv_id
    simpa using h
  have hinv2 : ∀ Z, (e2.hom.app Z) ≫ (e2.inv.app Z) = 𝟙 _ := fun Z => by
    have h := congrArg (fun α : ((t.app ⟨op Tt⟩).toFunctor ⋙
        ((q'.vcomp s').app ⟨op Tt⟩).toFunctor) ⟶ ((t.app ⟨op Tt⟩).toFunctor ⋙
        ((q'.vcomp s').app ⟨op Tt⟩).toFunctor) => α.app Z) e2.hom_inv_id
    simpa using h
  have hFull : ((t.app ⟨op Tt⟩).toFunctor).Full := by
    constructor
    intro X Y φ
    obtain ⟨g, hg⟩ := Functor.map_surjective
      (((m.c.app ⟨op Tt⟩).toFunctor.prod' ((q.vcomp s).app ⟨op Tt⟩).toFunctor))
      (CategoryTheory.Prod.mkHom
        ((e1.inv.app X) ≫ (m'.c.app ⟨op Tt⟩).toFunctor.map φ ≫ (e1.hom.app Y))
        ((e2.inv.app X) ≫ ((q'.vcomp s').app ⟨op Tt⟩).toFunctor.map φ ≫ (e2.hom.app Y)))
    refine ⟨g, ?_⟩
    have hg1 : (m.c.app ⟨op Tt⟩).toFunctor.map g =
        (e1.inv.app X) ≫ (m'.c.app ⟨op Tt⟩).toFunctor.map φ ≫ (e1.hom.app Y) :=
      congrArg (fun ψ => ψ.1) hg
    have hg2 : ((q.vcomp s).app ⟨op Tt⟩).toFunctor.map g =
        (e2.inv.app X) ≫ ((q'.vcomp s').app ⟨op Tt⟩).toFunctor.map φ ≫ (e2.hom.app Y) :=
      congrArg (fun ψ => ψ.2) hg
    apply Functor.map_injective
      (((m'.c.app ⟨op Tt⟩).toFunctor.prod' ((q'.vcomp s').app ⟨op Tt⟩).toFunctor))
    apply CategoryTheory.Prod.hom_ext
    · show (m'.c.app ⟨op Tt⟩).toFunctor.map ((t.app ⟨op Tt⟩).toFunctor.map g) =
        (m'.c.app ⟨op Tt⟩).toFunctor.map φ
      have hn := e1.hom.naturality g
      simp only [Functor.comp_obj, Functor.comp_map] at hn
      apply (cancel_mono (e1.hom.app Y)).mp
      rw [hn]
      simp [hg1, ← Category.assoc, hinv1]
    · show ((q'.vcomp s').app ⟨op Tt⟩).toFunctor.map ((t.app ⟨op Tt⟩).toFunctor.map g) =
        ((q'.vcomp s').app ⟨op Tt⟩).toFunctor.map φ
      have hn := e2.hom.naturality g
      simp only [Functor.comp_obj, Functor.comp_map] at hn
      apply (cancel_mono (e2.hom.app Y)).mp
      rw [hn]
      simp [hg2, ← Category.assoc, hinv2]
  have hFaith : ((t.app ⟨op Tt⟩).toFunctor).Faithful := by
    constructor
    intro X Y f g hfg
    apply Functor.map_injective
      (((m.c.app ⟨op Tt⟩).toFunctor.prod' ((q.vcomp s).app ⟨op Tt⟩).toFunctor))
    apply CategoryTheory.Prod.hom_ext
    · show (m.c.app ⟨op Tt⟩).toFunctor.map f = (m.c.app ⟨op Tt⟩).toFunctor.map g
      have hn1 := congrArg ((m'.c.app ⟨op Tt⟩).toFunctor.map) hfg
      have hn := e1.hom.naturality f
      have hn' := e1.hom.naturality g
      simp only [Functor.comp_obj, Functor.comp_map] at hn hn'
      apply (cancel_epi (e1.hom.app X)).mp
      rw [← hn, ← hn', hn1]
    · show ((q.vcomp s).app ⟨op Tt⟩).toFunctor.map f =
        ((q.vcomp s).app ⟨op Tt⟩).toFunctor.map g
      have hn1 := congrArg (((q'.vcomp s').app ⟨op Tt⟩).toFunctor.map) hfg
      have hn := e2.hom.naturality f
      have hn' := e2.hom.naturality g
      simp only [Functor.comp_obj, Functor.comp_map] at hn hn'
      apply (cancel_epi (e2.hom.app X)).mp
      rw [← hn, ← hn', hn1]
  have hEss : ((t.app ⟨op Tt⟩).toFunctor).EssSurj := by
    constructor
    intro y
    obtain ⟨x, ex⟩ := Functor.EssSurj.mem_essImage
      (((m.c.app ⟨op Tt⟩).toFunctor.prod' ((q.vcomp s).app ⟨op Tt⟩).toFunctor))
      ((m'.c.app ⟨op Tt⟩).toFunctor.obj y, ((q'.vcomp s').app ⟨op Tt⟩).toFunctor.obj y)
    obtain ⟨ex⟩ := ex
    refine ⟨x, ⟨?_⟩⟩
    have ec : (m.c.app ⟨op Tt⟩).toFunctor.obj x ≅ (m'.c.app ⟨op Tt⟩).toFunctor.obj y :=
      (CategoryTheory.Prod.fst _ _).mapIso ex
    have es : ((q.vcomp s).app ⟨op Tt⟩).toFunctor.obj x ≅
        ((q'.vcomp s').app ⟨op Tt⟩).toFunctor.obj y :=
      (CategoryTheory.Prod.snd _ _).mapIso ex
    have eprod : ((m'.c.app ⟨op Tt⟩).toFunctor.prod'
          ((q'.vcomp s').app ⟨op Tt⟩).toFunctor).obj ((t.app ⟨op Tt⟩).toFunctor.obj x) ≅
        ((m'.c.app ⟨op Tt⟩).toFunctor.prod'
          ((q'.vcomp s').app ⟨op Tt⟩).toFunctor).obj y :=
      CategoryTheory.Iso.prod ((e1.app x) ≪≫ ec) ((e2.app x) ≪≫ es)
    exact Functor.preimageIso (F :=
      ((m'.c.app ⟨op Tt⟩).toFunctor.prod' ((q'.vcomp s').app ⟨op Tt⟩).toFunctor)) eprod
  exact ⟨hFaith, hFull, hEss⟩

end HodgeAtoms.Stack
