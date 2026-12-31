module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.pull
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.cocycle.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.pull_square
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.descent
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_correction.exact

public noncomputable section
open CategoryTheory Pretriangulated Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] [Flat G.hom]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (a : DmStackGroupAction (G := G) X toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)

/-- Transport across an equality of stack maps is natural on module pullbacks, in
universe `u` (compare `dmPullbackTransportSquare`, stated in universe 0). -/
theorem dmPullbackTransportSquareAtU {T : StackInGroupoids.{u}} (hu : IsDeligneMumford T)
    {B F : DifferentialStackModules X}
    (q : B ⟶ F) {s t : StackInGroupoids.Hom T X} (st : s = t) :
    CommSq ((dmModulePullback s hX hu).map q)
      (eqToHom (congrArg (fun k => (dmModulePullback k hX hu).obj B) st))
      (eqToHom (congrArg (fun k => (dmModulePullback k hX hu).obj F) st))
      ((dmModulePullback t hX hu).map q) := by
  subst t
  exact ⟨by simp⟩

/-- Equality of the upper arrows of two pullback squares follows from equality on
the target modules when the common outgoing vertical map is monic, in universe `u`
(compare `cocycleLawAlongMono`, stated in universe 0). -/
theorem cocycleLawAlongMonoAtU {T : StackInGroupoids.{u}} (hu : IsDeligneMumford T)
    {B F : DifferentialStackModules X}
    (q : B ⟶ F) {i j k r : StackInGroupoids.Hom T X}
    (jr : j = r) (ik : i = k)
    {x : (dmModulePullback i hX hu).obj B ⟶ (dmModulePullback j hX hu).obj B}
    {x' : (dmModulePullback i hX hu).obj F ⟶ (dmModulePullback j hX hu).obj F}
    {y : (dmModulePullback k hX hu).obj B ⟶ (dmModulePullback r hX hu).obj B}
    {y' : (dmModulePullback k hX hu).obj F ⟶ (dmModulePullback r hX hu).obj F}
    (hx : CommSq ((dmModulePullback i hX hu).map q) x x' ((dmModulePullback j hX hu).map q))
    (hy : CommSq ((dmModulePullback k hX hu).map q) y y' ((dmModulePullback r hX hu).map q))
    [Mono ((dmModulePullback r hX hu).map q)] (h : HEq x' y') : HEq x y := by
  subst j k
  apply heq_of_eq
  rw [← cancel_mono ((dmModulePullback r hX hu).map q), ← hx.w, ← hy.w, eq_of_heq h]

/-- If two squares between pullbacks over equal stack maps agree on the source of
an epimorphism, they agree on its target, in universe `u` (compare
`cocycleLawAlongEpi`, stated in universe 0). -/
theorem cocycleLawAlongEpiAtU {T : StackInGroupoids.{u}} (hu : IsDeligneMumford T)
    {B F : DifferentialStackModules X}
    (q : B ⟶ F) [Epi q] {i j k r : StackInGroupoids.Hom T X}
    (jr : j = r) (ik : i = k)
    {x : (dmModulePullback i hX hu).obj B ⟶ (dmModulePullback j hX hu).obj B}
    {x' : (dmModulePullback i hX hu).obj F ⟶ (dmModulePullback j hX hu).obj F}
    {y : (dmModulePullback k hX hu).obj B ⟶ (dmModulePullback r hX hu).obj B}
    {y' : (dmModulePullback k hX hu).obj F ⟶ (dmModulePullback r hX hu).obj F}
    (hx : CommSq ((dmModulePullback i hX hu).map q) x x' ((dmModulePullback j hX hu).map q))
    (hy : CommSq ((dmModulePullback k hX hu).map q) y y' ((dmModulePullback r hX hu).map q))
    (h : HEq x y) : HEq x' y' := by
  subst j k
  have hpres : (dmModulePullback i hX hu).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (dmModulePullbackAdj i hX hu)
  apply heq_of_eq
  apply (cancel_epi ((dmModulePullback i hX hu).map q)).mp
  exact hx.w.trans ((congrArg (fun z => z ≫ (dmModulePullback r hX hu).map q)
    (eq_of_heq h)).trans hy.w.symm)

/-- The three pullback faces satisfy the cocycle on a submodule if they do on the
ambient module and the inclusion is monic after the last projection, in universe
`u` (compare `monoFaceMaps`, stated in universe 0). -/
theorem monoFaceMapsAtU {D T : StackInGroupoids.{u}} (hd : IsDeligneMumford D)
    (hu : IsDeligneMumford T) (m c r : StackInGroupoids.Hom T D) (p u : StackInGroupoids.Hom D X)
    (e₁ : m.vcomp p = r.vcomp p) (e₂ : m.vcomp u = c.vcomp u) (e₃ : c.vcomp p = r.vcomp u)
    {B F : DifferentialStackModules X}
    (q : B ⟶ F) [Mono ((dmModulePullback (r.vcomp p) hX hu).map q)]
    (b : (dmModulePullback p hX hd).obj B ≅ (dmModulePullback u hX hd).obj B)
    (f : (dmModulePullback p hX hd).obj F ≅ (dmModulePullback u hX hd).obj F)
    (h : CommSq ((dmModulePullback p hX hd).map q) b.hom f.hom ((dmModulePullback u hX hd).map q))
    (hb : HEq (dmModulePullbackHom m hu hd hX f.inv)
      (dmModulePullbackHom c hu hd hX f.inv ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hu).obj F) e₃) ≫
        dmModulePullbackHom r hu hd hX f.inv)) :
    HEq (dmModulePullbackHom m hu hd hX b.inv)
      (dmModulePullbackHom c hu hd hX b.inv ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hu).obj B) e₃) ≫
        dmModulePullbackHom r hu hd hX b.inv) := by
  have hi := h.vert_inv
  have x := dmModulePullbackHom_naturality m hu hd hX q _ _ hi
  have y := dmModulePullbackHom_naturality c hu hd hX q _ _ hi
  have z := dmModulePullbackHom_naturality r hu hd hX q _ _ hi
  have w := dmPullbackTransportSquareAtU hX hu q e₃
  exact cocycleLawAlongMonoAtU hX hu q e₁ e₂ x (y.vert_comp (w.vert_comp z)) hb

/-- The pullback composition equation for three faces descends through an
intertwining epimorphism if the face composites agree, in universe `u` (compare
`epiFaceMaps`, stated in universe 0). -/
theorem epiFaceMapsAtU {D T : StackInGroupoids.{u}} (hd : IsDeligneMumford D)
    (hu : IsDeligneMumford T) (m c r : StackInGroupoids.Hom T D) (p u : StackInGroupoids.Hom D X)
    (e₁ : m.vcomp p = r.vcomp p) (e₂ : m.vcomp u = c.vcomp u) (e₃ : c.vcomp p = r.vcomp u)
    {B F : DifferentialStackModules X}
    (q : B ⟶ F) [Epi q]
    (b : (dmModulePullback p hX hd).obj B ≅ (dmModulePullback u hX hd).obj B)
    (f : (dmModulePullback p hX hd).obj F ≅ (dmModulePullback u hX hd).obj F)
    (h : CommSq ((dmModulePullback p hX hd).map q) b.hom f.hom ((dmModulePullback u hX hd).map q))
    (hb : HEq (dmModulePullbackHom m hu hd hX b.inv)
      (dmModulePullbackHom c hu hd hX b.inv ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hu).obj B) e₃) ≫
        dmModulePullbackHom r hu hd hX b.inv)) :
    HEq (dmModulePullbackHom m hu hd hX f.inv)
      (dmModulePullbackHom c hu hd hX f.inv ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hu).obj F) e₃) ≫
        dmModulePullbackHom r hu hd hX f.inv) := by
  have hi := h.vert_inv
  have x := dmModulePullbackHom_naturality m hu hd hX q _ _ hi
  have y := dmModulePullbackHom_naturality c hu hd hX q _ _ hi
  have z := dmModulePullbackHom_naturality r hu hd hX q _ _ hi
  have w := dmPullbackTransportSquareAtU hX hu q e₃
  exact cocycleLawAlongEpiAtU hX hu q e₁ e₂ x (y.vert_comp (w.vert_comp z)) hb

/-- The cocycle law transfers to a subobject via any monomorphism intertwining the linearizations. -/
theorem twoTermCocycleLaw_of_mono
    (hT : IsDeligneMumford (tripDom (G := G) toBase))
    {M N : DifferentialStackModules X} (ι : N ⟶ M) [Mono ι]
    (linM : (dmModulePullback
      (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      hX hG).obj M ≅
      (dmModulePullback a.smul hX hG).obj M)
    (hcocycleM : twoTermCocycleLaw S G hX a hG hT linM)
    (linN : (dmModulePullback
      (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      hX hG).obj N ≅
      (dmModulePullback a.smul hX hG).obj N)
    (hcomm : (dmModulePullback
      (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      hX hG).map ι ≫ linM.hom =
      linN.hom ≫ (dmModulePullback a.smul hX hG).map ι) :
    twoTermCocycleLaw S G hX a hG hT linN := by
  have hsq : CommSq ((dmModulePullback
        (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).map ι)
      linN.hom linM.hom ((dmModulePullback a.smul hX hG).map ι) := ⟨hcomm⟩
  haveI : PreservesFiniteLimits (dmModulePullback
      (Pseudofunctor.StrongTrans.vcomp a.faceDrop
        (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)) hX hT) :=
    (actionPullback_exact hX a hG hT).2.2.1
  haveI : Mono ((dmModulePullback
      (Pseudofunctor.StrongTrans.vcomp a.faceDrop
        (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)) hX hT).map ι) :=
    inferInstance
  refine twoTermCocycleLaw_of_pullbackHom_heq hX a hG hT linN rfl rfl rfl rfl rfl
    (equivariantLinearization_hbq S G a) (θ := linN.inv) HEq.rfl ?_
  exact monoFaceMapsAtU hX hG hT a.mulWhisker (a.assoc.vcomp a.actWhisker) a.faceDrop
    (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) a.smul
    (a.mulWhisker_snd.trans a.faceDrop_snd.symm) a.mul_smul (equivariantLinearization_hbq S G a)
    ι linN linM hsq
    (twoTermCocycleLaw_pullbackHom hX a hG hT linM rfl rfl rfl rfl rfl
      (equivariantLinearization_hbq S G a) (θ := linM.inv) HEq.rfl hcocycleM)

/-- The cocycle law transfers to a quotient via any epimorphism intertwining the linearizations. -/
theorem twoTermCocycleLaw_of_epi
    (hT : IsDeligneMumford (tripDom (G := G) toBase))
    {M Q : DifferentialStackModules X} (π : M ⟶ Q) [Epi π]
    (linM : (dmModulePullback
      (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      hX hG).obj M ≅
      (dmModulePullback a.smul hX hG).obj M)
    (hcocycleM : twoTermCocycleLaw S G hX a hG hT linM)
    (linQ : (dmModulePullback
      (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      hX hG).obj Q ≅
      (dmModulePullback a.smul hX hG).obj Q)
    (hcomm : (dmModulePullback
      (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      hX hG).map π ≫ linQ.hom =
      linM.hom ≫ (dmModulePullback a.smul hX hG).map π) :
    twoTermCocycleLaw S G hX a hG hT linQ := by
  have hsq : CommSq ((dmModulePullback
        (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).map π)
      linM.hom linQ.hom ((dmModulePullback a.smul hX hG).map π) := ⟨hcomm⟩
  refine twoTermCocycleLaw_of_pullbackHom_heq hX a hG hT linQ rfl rfl rfl rfl rfl
    (equivariantLinearization_hbq S G a) (θ := linQ.inv) HEq.rfl ?_
  exact epiFaceMapsAtU hX hG hT a.mulWhisker (a.assoc.vcomp a.actWhisker) a.faceDrop
    (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) a.smul
    (a.mulWhisker_snd.trans a.faceDrop_snd.symm) a.mul_smul (equivariantLinearization_hbq S G a)
    π linM linQ hsq
    (twoTermCocycleLaw_pullbackHom hX a hG hT linM rfl rfl rfl rfl rfl
      (equivariantLinearization_hbq S G a) (θ := linM.inv) HEq.rfl hcocycleM)

end HodgeAtoms
