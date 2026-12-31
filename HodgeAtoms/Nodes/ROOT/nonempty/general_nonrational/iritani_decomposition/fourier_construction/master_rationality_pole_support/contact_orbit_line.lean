module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_torsor_line
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_orbit_marks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_orbit_transition
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import StacksFrontier.AlgebraicGeometry.Groupoids.DescentIso

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Stack

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation

set_option cleanup.letToHave false


open CartesianMonoidalCategory Scheme.Modules Stacks.Groupoids
attribute [local irreducible] CartesianMonoidalCategory.lift
open Pseudofunctor.CoGrothendieck (map)

/-- Transport both ends of a transition by equalities of the evaluation maps. -/
theorem contact_orbit_conjugate {D X : Scheme.{0}} (L : X.Modules) {M : D.Modules}
    {a b d e : D ⟶ X} (i : M ⟶ (pullback b).obj L) (j : M ⟶ (pullback e).obj L)
    (h : a = b) (h' : d = e)
    {T : Scheme.{0}} (r : D ⟶ T) (α β : T ⟶ X)
    (φ : (pullback α).obj L ⟶ (pullback β).obj L)
    (r₀ : D ⟶ T) (hr : r = r₀)
    (p : r ≫ β = b) (q : r ≫ α = e)
    (w : j ≫ (pullbackCongr q.symm).hom.app L ≫ (pullbackComp r α).inv.app L ≫
      (pullback r).map φ ≫ (pullbackComp r β).hom.app L ≫ (pullbackCongr p).hom.app L = i) :
    ∃ (ha : d = r₀ ≫ α) (hp : r₀ ≫ β = a),
    j ≫ (pullbackCongr h'.symm).hom.app L ≫ (pullbackCongr ha).hom.app L ≫
      reindexHom r₀ φ ≫ (pullbackCongr hp).hom.app L =
    i ≫ (pullbackCongr h.symm).hom.app L := by
  subst r₀
  refine ⟨h'.trans q.symm, p.trans h.symm, ?_⟩
  rw [← w]
  simp only [reindexHom, Category.assoc, pullbackCongr_hom_app_comp_assoc, pullbackCongr_hom_app_comp]

/-- Compatibility of an orbit-cover comparison with a change of representative. -/
abbrev ContactOrbitLaw {D V W X T : Scheme.{0}} (r r' : D ⟶ V)
    (cover : V ⟶ W) (q : V ⟶ X) (u : D ⟶ T) (a p : T ⟶ X)
    (M : W.Modules) (L : X.Modules)
    (e : (pullback cover).obj M ≅ (pullback q).obj L)
    (φ : (pullback a).obj L ⟶ (pullback p).obj L) (hw : r' ≫ cover = r ≫ cover) : Prop :=
  ∃ (ha : r' ≫ q = u ≫ a) (hp : u ≫ p = r ≫ q),
    (pullback r').map e.hom ≫ (pullbackComp r' q).hom.app L ≫
      (pullbackCongr ha).hom.app L ≫ reindexHom u φ ≫ (pullbackCongr hp).hom.app L =
    (pullbackComp r' cover).hom.app M ≫ (pullbackCongr hw).hom.app M ≫
      (pullbackComp r cover).inv.app M ≫ (pullback r).map e.hom ≫ (pullbackComp r q).hom.app L

/-- Two Cartesian transitions with a common composite give the orbit law
when the marked fibres are related by the reindexed action. -/
theorem contact_orbit_transition_law {Q : StackInGroupoids.{0}} (B : StackFiniteLocallyFreeModule Q)
    {x y z : Q.toSchPseudofunctor.CoGrothendieck} (k l : x ⟶ y) (m : y ⟶ z)
    (h : l ≫ m = k ≫ m)
    {X : Scheme.{0}} (M : X.Modules) (f : y.base ⟶ X) (u v : x.base ⟶ X)
    (e : (B.pullback y).obj ≅ (pullback f).obj M)
    (i : (B.pullback x).obj ≅ (pullback u).obj M)
    (j : (B.pullback x).obj ≅ (pullback v).obj M)
    (hu : k.base ≫ f = u) (hv : l.base ≫ f = v)
    (hi : (stackFiniteLocallyFree_trans B k).hom.hom ≫ i.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj k.base (B.pullback y)) ≫
      (pullback k.base).map e.hom ≫ (pullbackComp k.base f).hom.app M ≫
        (pullbackCongr hu).hom.app M)
    (hj : (stackFiniteLocallyFree_trans B l).hom.hom ≫ j.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj l.base (B.pullback y)) ≫
      (pullback l.base).map e.hom ≫ (pullbackComp l.base f).hom.app M ≫
        (pullbackCongr hv).hom.app M)
    {T : Scheme.{0}} (r : x.base ⟶ T) (a p : T ⟶ X)
    (φ : (pullback a).obj M ⟶ (pullback p).obj M)
    (r' : x.base ⟶ T) (hr : r' = r)
    (hc : ∃ (ha' : r' ≫ a = v) (hp' : r' ≫ p = u),
      j.hom ≫ (pullbackCongr ha'.symm).hom.app M ≫ (pullbackComp r' a).inv.app M ≫
      (pullback r').map φ ≫ (pullbackComp r' p).hom.app M ≫ (pullbackCongr hp').hom.app M = i.hom) :
    ContactOrbitLaw k.base l.base m.base f r a p (B.pullback z).obj M
      (contact_orbit_iso B m ≪≫ e) φ (congrArg (fun a : x ⟶ z => a.base) h) := by
  obtain ⟨ha', hp', hφ'⟩ := hc
  obtain ⟨ha, hp, hφ⟩ := contact_orbit_conjugate M i.hom j.hom hu hv r' a p φ r hr hp' ha' hφ'
  exact ⟨ha, hp, contact_orbit_transition B k l m h M f u v e i j hu hv hi hj
    ((pullbackCongr ha).hom.app M ≫ reindexHom r φ ≫ (pullbackCongr hp).hom.app M) hφ⟩

theorem contact_orbit_pair {Q : StackInGroupoids.{0}}
    {S₀ : Scheme.{0}} (G : Grp (Over S₀)) {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ S₀) [act : ModObj G.X (Over.mk f₀)]
    (L : InvertibleSheaf X₀)
    (lin : @CoherentLinearizationGeneral S₀ G.X inferInstance X₀ f₀ act L.obj)
    (R : Q.toSchPseudofunctor.CoGrothendieck ⥤
      (quotientSlice G.X (Over.mk (𝟙 S₀))).CoGrothendieck)
    (χ : R ⋙ totalProj _ ≅ Pseudofunctor.CoGrothendieck.forget Q.toSchPseudofunctor) (ev : ∀ x : Q.toSchPseudofunctor.CoGrothendieck,
      {s : (R.obj x).base ⟶ ((torsorTotalSpace G).obj (R.obj x)).X //
        s ≫ (torsorTotalProjection G).app (R.obj x) = 𝟙 _} → ((R.obj x).base ⟶ (Over.mk f₀)))
    (B : StackFiniteLocallyFreeModule Q)
    (hB : ContactTorsorLine (Q := Q) G (Over.mk f₀) L lin R χ ev B)
    {y z : Q.toSchPseudofunctor.CoGrothendieck} (m : y ⟶ z) (w : y.base ⟶ S₀)
    (t : (quotientSlice G.X (Over.mk (𝟙 S₀))).CoGrothendieck) (ρ : R.obj y ⟶ t) :
    let E := torsorTotalSpace G
    let V := Over.mk w
    ∀ (s : {s : (R.obj y).base ⟶ (E.obj (R.obj y)).X //
      s ≫ (torsorTotalProjection G).app (R.obj y) = 𝟙 _})
      (p : V ⟶ (E.obj t).X) (q : V.left ⟶ X₀),
      (s.val ≫ (E.map ρ).hom).left = χ.hom.app y ≫ p.left →
      χ.inv.app y ≫ (ev y s).left = q →
      let a := (ModObj.smul (M := G.X) (X := (Over.mk f₀))).left
      let pr := (snd G.X (Over.mk f₀)).left
      ∃ e : (pullback m.base).obj (B.pullback z).obj ≅ (pullback q).obj L.obj,
        ∀ (x : Q.toSchPseudofunctor.CoGrothendieck) (K J : x ⟶ y)
          (hm : J ≫ m = K ≫ m) (_ : R.map K ≫ ρ = R.map J ≫ ρ)
          (d : x.base ⟶ S₀) (hK : K.base ≫ w = d) (hJ : J.base ≫ w = d)
          (g : Over.mk d ⟶ G.X) (c : Over.mk d ⟶ Over.mk f₀),
          let r : Over.mk d ⟶ V := Over.homMk K.base hK
          let r' : Over.mk d ⟶ V := Over.homMk J.base hJ
          let hw : J.base ≫ m.base = K.base ≫ m.base := congrArg (fun f : x ⟶ z => f.base) hm
          g • (r ≫ p) = r' ≫ p → K.base ≫ q = c.left →
          ∀ (w : x.base ⟶ (G.X ⊗ Over.mk f₀).left), (lift g c).left = w →
          ContactOrbitLaw K.base J.base m.base q w a pr (B.pullback z).obj
            L.obj e lin.pullbackIso.hom hw := by
  intro E V s p q hs hq
  subst q
  obtain ⟨e, nat, changeSec⟩ := (contactTorsorLine_iff G (Over.mk f₀) L lin R χ ev B).mp hB
  refine ⟨contact_orbit_iso B m ≪≫ e y s, ?_⟩
  as_aux_lemma =>
    intro x K J hm hρ d hK hJ g c r r' hw hg hc w₀ hw₀
    obtain ⟨u, v, g', hu, hv, huv, hgc⟩ :=
      contact_orbit_marks (X := (Over.mk f₀)) G (R.map K) (R.map J) ρ hρ r r' g
        (χ.app x) (χ.app y) (χ.hom.naturality K) (χ.hom.naturality J) p s hs hg
    as_aux_lemma =>
      obtain ⟨hku, h1⟩ := nat K u s hu
      obtain ⟨hjv, h2⟩ := nat J v s hv
      have hex := changeSec x u v g' huv
      have hz := hgc (ev x u) c (hku.symm.trans hc)
      have hu₀ : χ.inv.app x ≫ (lift g' (ev x u)).left = w₀ := by
        as_aux_lemma => exact hz.trans hw₀
      as_aux_lemma =>
        refine contact_orbit_transition_law B K J m hm L.obj
          (χ.inv.app y ≫ (ev y s).left) (χ.inv.app x ≫ (ev x u).left)
          (χ.inv.app x ≫ (ev x v).left) (e y s) (e x u) (e x v) hku hjv ?_ ?_
          w₀ (ModObj.smul (M := G.X) (X := (Over.mk f₀))).left (snd G.X (Over.mk f₀)).left
          lin.pullbackIso.hom (χ.inv.app x ≫ (lift g' (ev x u)).left) hu₀ ?_
        · as_aux_lemma => exact h1
        · as_aux_lemma => exact h2
        · as_aux_lemma => exact hex

/-- Pull the quotient line along a scheme test. The marked section over its
orbit cover gives a line isomorphism compatible with each change of mark. -/
theorem contact_orbit_line {Q : StackInGroupoids.{0}}
    {S₀ : Scheme.{0}} (G : Grp (Over S₀)) {X₀ : Scheme.{0}} (f₀ : X₀ ⟶ S₀) [act : ModObj G.X (Over.mk f₀)]
    (L : InvertibleSheaf X₀)
    (lin : @CoherentLinearizationGeneral S₀ G.X inferInstance X₀ f₀ act L.obj)
    (R : Q.toSchPseudofunctor.CoGrothendieck ⥤
      (quotientSlice G.X (Over.mk (𝟙 S₀))).CoGrothendieck)
    (χ : R ⋙ totalProj _ ≅ Pseudofunctor.CoGrothendieck.forget Q.toSchPseudofunctor) (ev : ∀ x : Q.toSchPseudofunctor.CoGrothendieck,
      {s : (R.obj x).base ⟶ ((torsorTotalSpace G).obj (R.obj x)).X //
        s ≫ (torsorTotalProjection G).app (R.obj x) = 𝟙 _} → ((R.obj x).base ⟶ (Over.mk f₀)))
    (B : StackFiniteLocallyFreeModule Q)
    (hB : ContactTorsorLine (Q := Q) G (Over.mk f₀) L lin R χ ev B)
    {V W : Over S₀} (cover : V ⟶ W)
    (b : StackInGroupoids.Hom (schemeStack W.left) Q)
    (t : (quotientSlice G.X (Over.mk (𝟙 S₀))).CoGrothendieck)
    (ρ : map b ⋙ R ⟶ (Functor.const _).obj t) :
    let E := torsorTotalSpace G
    let y := (map b).obj ⟨V.left, ⟨⟨cover.left⟩⟩⟩
    let z := (map b).obj ⟨W.left, ⟨⟨𝟙 W.left⟩⟩⟩
    ∀ (s : {s : (R.obj y).base ⟶ (E.obj (R.obj y)).X //
      s ≫ (torsorTotalProjection G).app (R.obj y) = 𝟙 _})
      (p : V ⟶ (E.obj t).X) (q : V.left ⟶ X₀),
      (s.val ≫ (E.map (ρ.app ⟨V.left, ⟨⟨cover.left⟩⟩⟩)).hom).left = χ.hom.app y ≫ p.left →
      χ.inv.app y ≫ (ev y s).left = q →
      let a := (ModObj.smul (M := G.X) (X := (Over.mk f₀))).left
      let pr := (snd G.X (Over.mk f₀)).left
      ∃ e : (pullback cover.left).obj (B.pullback z).obj ≅ (pullback q).obj L.obj,
        ∀ (D : Over S₀) (r r' : D ⟶ V) (g : D ⟶ G.X) (c : D ⟶ (Over.mk f₀))
          (hw : r'.left ≫ cover.left = r.left ≫ cover.left),
          g • (r ≫ p) = r' ≫ p → r.left ≫ q = c.left →
          ∀ (w : D.left ⟶ (G.X ⊗ Over.mk f₀).left), (lift g c).left = w →
          ContactOrbitLaw r.left r'.left cover.left q w a pr (B.pullback z).obj
            L.obj e lin.pullbackIso.hom hw := by
  intro E y z s p q hs hq
  let Y : (schemeStack W.left).toSchPseudofunctor.CoGrothendieck := ⟨V.left, ⟨⟨cover.left⟩⟩⟩
  let Z : (schemeStack W.left).toSchPseudofunctor.CoGrothendieck := ⟨W.left, ⟨⟨𝟙 W.left⟩⟩⟩
  let m : Y ⟶ Z := ⟨cover.left, homOfEq (yoneda.obj W.left) (Category.comp_id cover.left).symm⟩
  obtain ⟨e, he⟩ := contact_orbit_pair G f₀ L lin R χ ev B hB ((map b).map m) V.hom t
    (ρ.app Y) s p q hs hq
  refine ⟨e, ?_⟩
  intro D r r' g c hw hg hc w hw₀
  let A : (schemeStack W.left).toSchPseudofunctor.CoGrothendieck :=
    ⟨D.left, ⟨⟨r.left ≫ cover.left⟩⟩⟩
  let k : A ⟶ Y := ⟨r.left, 𝟙 _⟩
  let l : A ⟶ Y := ⟨r'.left, homOfEq (yoneda.obj W.left) hw.symm⟩
  have hl : l ≫ m = k ≫ m := by
    apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ hw
    exact @Subsingleton.elim _ (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp (yoneda.obj W.left) (T := D.left) _ _) _ _
  let x := (map b).obj A
  let K := (map b).map k
  let J := (map b).map l
  have hρ : R.map K ≫ ρ.app Y = R.map J ≫ ρ.app Y := by
    exact (ρ.naturality k).trans (ρ.naturality l).symm
  have hm : J ≫ (map b).map m = K ≫ (map b).map m :=
    ((map b).map_comp l m).symm.trans ((congrArg (map b).map hl).trans ((map b).map_comp k m))
  exact he x K J hm hρ D.hom (Over.w r) (Over.w r') g c hg hc w hw₀

end HodgeAtoms
