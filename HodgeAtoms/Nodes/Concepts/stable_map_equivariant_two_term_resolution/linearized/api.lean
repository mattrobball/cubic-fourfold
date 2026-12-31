module
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.unit.api
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.cocycle.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.pull_square
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.group_square_flat
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_amplitude

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

private theorem equivariantPullbackIso {C D : Type*} [Category* C] [Category* D]
    (P A : C ⥤ D) [PreservesFiniteLimits P] [PreservesFiniteLimits A]
    {N L B M : C} {p : N ⟶ L} {d : N ⟶ B} {f : L ⟶ M} {g : B ⟶ M}
    (sq : IsPullback p d f g) (l : P.obj L ≅ A.obj L) (b : P.obj B ≅ A.obj B)
    (m : P.obj M ≅ A.obj M) (hf : CommSq (P.map f) l.hom m.hom (A.map f))
    (hg : CommSq (P.map g) b.hom m.hom (A.map g)) :
    ∃ n : P.obj N ≅ A.obj N, CommSq (P.map p) n.hom l.hom (A.map p) ∧
      CommSq (P.map d) n.hom b.hom (A.map d) := by
  have s := sq.map P
  have t := sq.map A
  let u := t.lift (P.map p ≫ l.hom) (P.map d ≫ b.hom)
    (by rw [Category.assoc, Category.assoc, ← hf.w, ← hg.w, ← Category.assoc, s.w, Category.assoc])
  let v := s.lift (A.map p ≫ l.inv) (A.map d ≫ b.inv)
    (by rw [Category.assoc, Category.assoc, ← hf.vert_inv.w, ← hg.vert_inv.w, ← Category.assoc, t.w, Category.assoc])
  have up : u ≫ A.map p = P.map p ≫ l.hom := t.lift_fst _ _ _
  have ud : u ≫ A.map d = P.map d ≫ b.hom := t.lift_snd _ _ _
  have vp : v ≫ P.map p = A.map p ≫ l.inv := s.lift_fst _ _ _
  have vd : v ≫ P.map d = A.map d ≫ b.inv := s.lift_snd _ _ _
  have uv : u ≫ v = 𝟙 _ := by
    apply s.hom_ext
    · rw [Category.assoc, vp, ← Category.assoc, up, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, vd, ← Category.assoc, ud, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  have vu : v ≫ u = 𝟙 _ := by
    apply t.hom_ext
    · rw [Category.assoc, up, ← Category.assoc, vp, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, ud, ← Category.assoc, vd, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  exact ⟨⟨u,v,uv,vu⟩, ⟨up.symm⟩, ⟨ud.symm⟩⟩

set_option backward.isDefEq.respectTransparency false
universe u
variable {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {t : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X) (a : DmStackGroupAction (G := G) X t)
    (hp : IsDeligneMumford (groupSchemeActionProduct G ⟨X, t⟩).X)
    (ht : IsDeligneMumford (tripDom (G := G) t))

private theorem pullbackLin_preserves {Y Z : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y Z)
    (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y)
    (hf : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) g) :
    PreservesFiniteLimits (dmModulePullback g hZ hY) := by
  rw [dmModulePullback_def]
  exact (representableFlat_modulePullback_exact g hZ hY hf).1

private theorem pullbackLin_unitTest {i j : StackInGroupoids.Hom X X}
    (hi : Pseudofunctor.StrongTrans.id X.toSchPseudofunctor = i)
    (hj : j = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    {N L B M : (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))} {p : N ⟶ L} {d : N ⟶ B} {f : L ⟶ M} {g : B ⟶ M}
    (sq : IsPullback p d f g)
    {n : (dmModulePullback i hX hX).obj N ⟶ (dmModulePullback j hX hX).obj N}
    {l : (dmModulePullback i hX hX).obj L ⟶ (dmModulePullback j hX hX).obj L}
    {b : (dmModulePullback i hX hX).obj B ⟶ (dmModulePullback j hX hX).obj B}
    (u : CommSq ((dmModulePullback i hX hX).map p) n l ((dmModulePullback j hX hX).map p))
    (v : CommSq ((dmModulePullback i hX hX).map d) n b ((dmModulePullback j hX hX).map d))
    (hl : HEq l (𝟙 ((dmModulePullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX).obj L)))
    (hb : HEq b (𝟙 ((dmModulePullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX).obj B))) :
    HEq n (𝟙 ((dmModulePullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX).obj N)) := by
  subst hi hj
  have : PreservesFiniteLimits (dmModulePullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX) :=
    preservesFiniteLimits_of_natIso (dmModulePullbackId hX).symm
  apply heq_of_eq
  apply (sq.map (dmModulePullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX)).hom_ext
  · rw [← u.w, eq_of_heq hl, Category.comp_id, Category.id_comp]
  · rw [← v.w, eq_of_heq hb, Category.comp_id, Category.id_comp]

private theorem pullbackLin_faceTest {T : StackInGroupoids.{u}} (ht : IsDeligneMumford T)
    {i j k r s t : StackInGroupoids.Hom T X} (jr : j = r) (ik : i = k)
    [PreservesFiniteLimits (dmModulePullback r hX ht)]
    {N L B M : (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))} {p : N ⟶ L} {d : N ⟶ B} {f : L ⟶ M} {g : B ⟶ M}
    (sq : IsPullback p d f g)
    {xN : (dmModulePullback i hX ht).obj N ⟶ (dmModulePullback j hX ht).obj N}
    {xL : (dmModulePullback i hX ht).obj L ⟶ (dmModulePullback j hX ht).obj L}
    {xB : (dmModulePullback i hX ht).obj B ⟶ (dmModulePullback j hX ht).obj B}
    (xp : CommSq ((dmModulePullback i hX ht).map p) xN xL ((dmModulePullback j hX ht).map p))
    (xd : CommSq ((dmModulePullback i hX ht).map d) xN xB ((dmModulePullback j hX ht).map d))
    {yN : (dmModulePullback k hX ht).obj N ⟶ (dmModulePullback s hX ht).obj N}
    {yL : (dmModulePullback k hX ht).obj L ⟶ (dmModulePullback s hX ht).obj L}
    {yB : (dmModulePullback k hX ht).obj B ⟶ (dmModulePullback s hX ht).obj B}
    (yp : CommSq ((dmModulePullback k hX ht).map p) yN yL ((dmModulePullback s hX ht).map p))
    (yd : CommSq ((dmModulePullback k hX ht).map d) yN yB ((dmModulePullback s hX ht).map d))
    {zN : (dmModulePullback t hX ht).obj N ⟶ (dmModulePullback r hX ht).obj N}
    {zL : (dmModulePullback t hX ht).obj L ⟶ (dmModulePullback r hX ht).obj L}
    {zB : (dmModulePullback t hX ht).obj B ⟶ (dmModulePullback r hX ht).obj B}
    (zp : CommSq ((dmModulePullback t hX ht).map p) zN zL ((dmModulePullback r hX ht).map p))
    (zd : CommSq ((dmModulePullback t hX ht).map d) zN zB ((dmModulePullback r hX ht).map d))
    {wN : (dmModulePullback s hX ht).obj N ⟶ (dmModulePullback t hX ht).obj N}
    {wL : (dmModulePullback s hX ht).obj L ⟶ (dmModulePullback t hX ht).obj L}
    {wB : (dmModulePullback s hX ht).obj B ⟶ (dmModulePullback t hX ht).obj B}
    (wp : CommSq ((dmModulePullback s hX ht).map p) wN wL ((dmModulePullback t hX ht).map p))
    (wd : CommSq ((dmModulePullback s hX ht).map d) wN wB ((dmModulePullback t hX ht).map d))
    (hl : HEq xL (yL ≫ wL ≫ zL)) (hb : HEq xB (yB ≫ wB ≫ zB)) :
    HEq xN (yN ≫ wN ≫ zN) := by
  subst j k
  apply heq_of_eq
  apply (sq.map (dmModulePullback r hX ht)).hom_ext
  · exact xp.w.symm.trans ((congrArg (fun a => (dmModulePullback i hX ht).map p ≫ a)
      (eq_of_heq hl)).trans (yp.vert_comp (wp.vert_comp zp)).w)
  · exact xd.w.symm.trans ((congrArg (fun a => (dmModulePullback i hX ht).map d ≫ a)
      (eq_of_heq hb)).trans (yd.vert_comp (wd.vert_comp zd)).w)

private theorem pullbackLin_castSq {T : StackInGroupoids.{u}} (ht : IsDeligneMumford T)
    {s t : StackInGroupoids.Hom T X} (st : s = t)
    {N L : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (p : N ⟶ L) :
    CommSq ((dmModulePullback s hX ht).map p)
      (eqToHom (congrArg (fun k => (dmModulePullback k hX ht).obj N) st))
      (eqToHom (congrArg (fun k => (dmModulePullback k hX ht).obj L) st))
      ((dmModulePullback t hX ht).map p) := by
  subst t
  exact ⟨by simp⟩

private theorem pullbackLin_unitMaps {D : StackInGroupoids.{u}} (hp : IsDeligneMumford D)
    (w : StackInGroupoids.Hom X D) (q a : StackInGroupoids.Hom D X)
    (e₁ : Pseudofunctor.StrongTrans.id X.toSchPseudofunctor = w.vcomp q)
    (e₂ : w.vcomp a = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    {N L B M : (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))} {p : N ⟶ L} {d : N ⟶ B} {f : L ⟶ M} {g : B ⟶ M}
    (sq : IsPullback p d f g)
    (l : (dmModulePullback q hX hp).obj L ≅ (dmModulePullback a hX hp).obj L)
    (b : (dmModulePullback q hX hp).obj B ≅ (dmModulePullback a hX hp).obj B)
    (n : (dmModulePullback q hX hp).obj N ≅
      (dmModulePullback a hX hp).obj N)
    (hn : CommSq ((dmModulePullback q hX hp).map p)
      n.hom l.hom ((dmModulePullback a hX hp).map p))
    (hd : CommSq ((dmModulePullback q hX hp).map d)
      n.hom b.hom ((dmModulePullback a hX hp).map d))
    (hl : HEq (dmModulePullbackHom w hX hp hX l.hom)
      (𝟙 ((dmModulePullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX).obj L)))
    (hb : HEq (dmModulePullbackHom w hX hp hX b.hom)
      (𝟙 ((dmModulePullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX).obj B)))
    : HEq (dmModulePullbackHom w hX hp hX n.hom)
      (𝟙 ((dmModulePullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX).obj N)) := by
  exact pullbackLin_unitTest hX e₁ e₂ sq
    (dmModulePullbackHom_naturality w hX hp hX p _ _ hn)
    (dmModulePullbackHom_naturality w hX hp hX d _ _ hd) hl hb

private theorem pullbackLin_unitLaw
    {N L B M : (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))} {p : N ⟶ L} {d : N ⟶ B} {f : L ⟶ M} {g : B ⟶ M}
    (sq : IsPullback p d f g)
    (l : DmStackModuleLinearization S G hX a hp ht L)
    (b : DmStackModuleLinearization S G hX a hp ht B)
    (n : (dmModulePullback (Z := X) (groupSchemeActionProjectionPseudofunctor G ⟨X,t⟩) hX hp).obj N ≅
      (dmModulePullback a.smul hX hp).obj N)
    (hn : CommSq ((dmModulePullback (Z := X) (groupSchemeActionProjectionPseudofunctor G ⟨X,t⟩) hX hp).map p)
      n.hom l.lin.hom ((dmModulePullback a.smul hX hp).map p))
    (hd : CommSq ((dmModulePullback (Z := X) (groupSchemeActionProjectionPseudofunctor G ⟨X,t⟩) hX hp).map d)
      n.hom b.lin.hom ((dmModulePullback a.smul hX hp).map d))
    : twoTermUnitLaw S G hX a hp n := by
  let q : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨X,t⟩).X X := groupSchemeActionProjectionPseudofunctor G ⟨X,t⟩
  · apply twoTermUnitLaw_of_pullbackHom_heq_id hX a hp n
    refine pullbackLin_unitMaps hX hp a.unitMap q a.smul a.unitMap_snd.symm a.one_smul sq l.lin b.lin n ?_ ?_ ?_ ?_
    · as_aux_lemma => exact hn
    · as_aux_lemma => exact hd
    · as_aux_lemma => exact twoTermUnitLaw_pullbackHom hX a hp l.lin l.unit
    · as_aux_lemma => exact twoTermUnitLaw_pullbackHom hX a hp b.lin b.unit

private theorem pullbackLin_faceMaps {D T : StackInGroupoids.{u}} (hp : IsDeligneMumford D)
    (ht : IsDeligneMumford T) (m c r : StackInGroupoids.Hom T D) (q a : StackInGroupoids.Hom D X)
    (e₁ : m.vcomp q = r.vcomp q) (e₂ : m.vcomp a = c.vcomp a) (e₃ : c.vcomp q = r.vcomp a)
    {N L B M : (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))} {p : N ⟶ L} {d : N ⟶ B} {f : L ⟶ M} {g : B ⟶ M}
    (sq : IsPullback p d f g)
    (l : (dmModulePullback q hX hp).obj L ≅ (dmModulePullback a hX hp).obj L)
    (b : (dmModulePullback q hX hp).obj B ≅ (dmModulePullback a hX hp).obj B)
    (n : (dmModulePullback q hX hp).obj N ≅
      (dmModulePullback a hX hp).obj N)
    (hn : CommSq ((dmModulePullback q hX hp).map p)
      n.hom l.hom ((dmModulePullback a hX hp).map p))
    (hd : CommSq ((dmModulePullback q hX hp).map d)
      n.hom b.hom ((dmModulePullback a hX hp).map d))
    [PreservesFiniteLimits (dmModulePullback (r.vcomp q) hX ht)]
    (hl : HEq (dmModulePullbackHom m ht hp hX l.inv)
      (dmModulePullbackHom c ht hp hX l.inv ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX ht).obj L) e₃) ≫
          dmModulePullbackHom r ht hp hX l.inv))
    (hb : HEq (dmModulePullbackHom m ht hp hX b.inv)
      (dmModulePullbackHom c ht hp hX b.inv ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX ht).obj B) e₃) ≫
          dmModulePullbackHom r ht hp hX b.inv))
    : HEq (dmModulePullbackHom m ht hp hX n.inv)
      (dmModulePullbackHom c ht hp hX n.inv ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX ht).obj N) e₃) ≫
          dmModulePullbackHom r ht hp hX n.inv) := by
  exact pullbackLin_faceTest hX ht e₁ e₂ sq
    (dmModulePullbackHom_naturality m ht hp hX p _ _ hn.vert_inv)
    (dmModulePullbackHom_naturality m ht hp hX d _ _ hd.vert_inv)
    (dmModulePullbackHom_naturality c ht hp hX p _ _ hn.vert_inv)
    (dmModulePullbackHom_naturality c ht hp hX d _ _ hd.vert_inv)
    (dmModulePullbackHom_naturality r ht hp hX p _ _ hn.vert_inv)
    (dmModulePullbackHom_naturality r ht hp hX d _ _ hd.vert_inv)
    (pullbackLin_castSq hX ht e₃ p) (pullbackLin_castSq hX ht e₃ d) hl hb

private theorem pullbackLin_faceLaw
    {N L B M : (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))} {p : N ⟶ L} {d : N ⟶ B} {f : L ⟶ M} {g : B ⟶ M}
    (sq : IsPullback p d f g)
    (l : DmStackModuleLinearization S G hX a hp ht L)
    (b : DmStackModuleLinearization S G hX a hp ht B)
    (n : (dmModulePullback (Z := X) (groupSchemeActionProjectionPseudofunctor G ⟨X,t⟩) hX hp).obj N ≅
      (dmModulePullback a.smul hX hp).obj N)
    (hn : CommSq ((dmModulePullback (Z := X) (groupSchemeActionProjectionPseudofunctor G ⟨X,t⟩) hX hp).map p)
      n.hom l.lin.hom ((dmModulePullback a.smul hX hp).map p))
    (hd : CommSq ((dmModulePullback (Z := X) (groupSchemeActionProjectionPseudofunctor G ⟨X,t⟩) hX hp).map d)
      n.hom b.lin.hom ((dmModulePullback a.smul hX hp).map d))
    {m c r : StackInGroupoids.Hom (tripDom (G := G) t) (groupSchemeActionProduct G ⟨X,t⟩).X}
    (hm : m = a.mulWhisker) (hc : c = a.assoc.vcomp a.actWhisker) (hr : r = a.faceDrop)
    (e₁ : m.vcomp (groupSchemeActionProjectionPseudofunctor G ⟨X,t⟩) =
      r.vcomp (groupSchemeActionProjectionPseudofunctor G ⟨X,t⟩))
    (e₂ : m.vcomp a.smul = c.vcomp a.smul)
    (e₃ : c.vcomp (groupSchemeActionProjectionPseudofunctor G ⟨X,t⟩) = r.vcomp a.smul)
    [PreservesFiniteLimits (dmModulePullback (Z := X) (r.vcomp (groupSchemeActionProjectionPseudofunctor G ⟨X,t⟩)) hX ht)]
    : twoTermCocycleLaw S G hX a hp ht n := by
  refine twoTermCocycleLaw_of_pullbackHom_heq hX a hp ht n hm hc hr rfl rfl
    e₃ (θ := n.inv) HEq.rfl ?_
  refine pullbackLin_faceMaps hX hp ht m c r (groupSchemeActionProjectionPseudofunctor G ⟨X,t⟩)
    a.smul e₁ e₂ e₃ sq l.lin b.lin n hn hd ?_ ?_
  · exact twoTermCocycleLaw_pullbackHom hX a hp ht l.lin hm hc hr rfl rfl e₃
      (θ := l.lin.inv) HEq.rfl l.cocycle
  · exact twoTermCocycleLaw_pullbackHom hX a hp ht b.lin hm hc hr rfl rfl e₃
      (θ := b.lin.inv) HEq.rfl b.cocycle

/-- The pullback of two equivariant morphisms inherits a linearization making both
projections equivariant. -/
theorem equivariantPullbackLinearization [AlgebraicGeometry.Flat G.hom]
    {N L B M : (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))} {p : N ⟶ L} {d : N ⟶ B} {f : L ⟶ M} {g : B ⟶ M}
    (sq : IsPullback p d f g)
    (l : DmStackModuleLinearization S G hX a hp ht L)
    (b : DmStackModuleLinearization S G hX a hp ht B)
    (m : DmStackModuleLinearization S G hX a hp ht M)
    (hf : (dmModulePullback (Z := X) (groupSchemeActionProjectionPseudofunctor G ⟨X, t⟩) hX hp).map f ≫ m.lin.hom = l.lin.hom ≫ (dmModulePullback a.smul hX hp).map f)
    (hg : (dmModulePullback (Z := X) (groupSchemeActionProjectionPseudofunctor G ⟨X, t⟩) hX hp).map g ≫ m.lin.hom = b.lin.hom ≫ (dmModulePullback a.smul hX hp).map g) :
    ∃ n : DmStackModuleLinearization S G hX a hp ht N,
      (dmModulePullback (Z := X) (groupSchemeActionProjectionPseudofunctor G ⟨X, t⟩) hX hp).map p ≫ l.lin.hom = n.lin.hom ≫ (dmModulePullback a.smul hX hp).map p ∧
      (dmModulePullback (Z := X) (groupSchemeActionProjectionPseudofunctor G ⟨X, t⟩) hX hp).map d ≫ b.lin.hom = n.lin.hom ≫ (dmModulePullback a.smul hX hp).map d := by
  have hG := schemeStackMap_representableFlat G.hom
  have : PreservesFiniteLimits (dmModulePullback (Z := X) (groupSchemeActionProjectionPseudofunctor G ⟨X, t⟩) hX hp) := pullbackLin_preserves _ hX hp
    (twoFibreProductSnd_isRepresentableWith (groupToBase (G := G)) t hG)
  have : PreservesFiniteLimits (dmModulePullback a.smul hX hp) := pullbackLin_preserves _ hX hp
    (isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_groupSchemeAction a) hG)
  have : PreservesFiniteLimits (dmModulePullback (Z := X) (a.faceDrop.vcomp (groupSchemeActionProjectionPseudofunctor G ⟨X, t⟩)) hX ht) := by
    apply pullbackLin_preserves
    rw [a.faceDrop_snd]
    exact twoFibreProductSnd_isRepresentableWith (gSqToS (G := G)) t (gSqToS_flat (G := G) inferInstance)
  obtain ⟨n,hn,hd⟩ := equivariantPullbackIso (dmModulePullback (Z := X) (groupSchemeActionProjectionPseudofunctor G ⟨X, t⟩) hX hp) (dmModulePullback a.smul hX hp) sq l.lin b.lin m.lin ⟨hf⟩ ⟨hg⟩
  exact ⟨⟨n, pullbackLin_unitLaw hX a hp ht sq l b n hn hd,
    pullbackLin_faceLaw hX a hp ht sq l b n hn hd rfl rfl rfl
      (a.mulWhisker_snd.trans a.faceDrop_snd.symm) a.mul_smul (equivariantLinearization_hbq S G a)⟩, hn.w, hd.w⟩

end HodgeAtoms
