module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_mate_iso_criterion

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

set_option backward.isDefEq.respectTransparency false in
/-- It suffices to lift the evaluated sections linearly on a generating family
of tests. No compatibility of the lifts on different tests is needed. -/
theorem modulePullback_isIso_of_section_lifts [HasBinaryProducts C]
    (φ : RingedToposMorphism R S) (N : SheafOfModules.{w} (ringCatSheaf R))
    (N' : SheafOfModules.{w} (ringCatSheaf S)) (α : (modulePullback R S φ).obj N ⟶ N')
    (good : D → Prop)
    (cover : ∀ U : D, Sieve.generate (fun V (_ : V ⟶ U) => good V) ∈ K U)
    (H : ∀ (U : D) (W : C)
      (p : (φ.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.obj (op U)),
      ∃ T ∈ K U, ∀ ⦃U' : D⦄ (f : U' ⟶ U), T f →
        ∃ (W' : C) (v : W' ⟶ W)
          (p' : (φ.geometric.L.obj
            ((presheafToSheaf J (Type w)).obj (yoneda.obj W'))).obj.obj (op U')),
          (φ.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map v))).hom.app (op U') p' =
              (φ.geometric.L.obj
                ((presheafToSheaf J (Type w)).obj (yoneda.obj W))).obj.map f.op p ∧
          ∀ (V : D) (k : V ⟶ U'), good V →
            let e (i : N.val.obj (op W')) : N'.val.obj (op V) := N'.val.map k.op
              (evaluateDirectImageSection
                (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
                  sheafCompose K (forget AddCommGrpCat.{w})).obj N')
                φ.geometric p' ((modulePullbackMateOnTypes φ N N' α).hom.app (op W') i))
            Submodule.span ((ringCatSheaf S).obj.obj (op V)) (Set.range e) = ⊤ ∧
            ∃ l : N'.val.obj (op V) →ₗ[(ringCatSheaf S).obj.obj (op V)]
                ((modulePullback R S φ).obj N).val.obj (op V),
              ∀ i, l (e i) = ((modulePullback R S φ).obj N).val.map k.op
                (modulePullbackPointValue φ N p' i)) :
    IsIso α := by
  apply modulePullback_isIso_of_local_presentations φ N N' α
  intro U W p
  obtain ⟨T, ht, step⟩ := H U W p
  refine ⟨T, ht, ?_⟩
  intro U' f hf
  obtain ⟨W', v, p', hp, loc⟩ := step f hf
  let A := ringCatSheaf S
  let P := (modulePullback R S φ).obj N
  let I := N.val.obj (op W')
  let x (i : I) : N'.val.obj (op U') := evaluateDirectImageSection
    (F := (SheafOfModules.toSheaf A ⋙ sheafCompose K (forget AddCommGrpCat.{w})).obj N')
    φ.geometric p' ((modulePullbackMateOnTypes φ N N' α).hom.app (op W') i)
  let y (i : I) : P.val.obj (op U') := modulePullbackPointValue φ N p' i
  refine ⟨W', v, p', hp, I, id, ?_, ?_, ?_⟩
  · intro m
    exact ⟨⊤, J.top_mem _, fun _ _ _ => Submodule.subset_span ⟨m, rfl⟩⟩
  · intro m
    refine ⟨_, cover U', ?_⟩
    rintro V h ⟨Y, a, g, hg, rfl⟩
    let e (i : I) : N'.val.obj (op Y) := N'.val.map g.op (x i)
    let e' (i : I) : N'.val.obj (op V) := N'.val.map (a ≫ g).op (x i)
    have gen : Submodule.span (A.obj.obj (op Y)) (Set.range e) = ⊤ := (loc Y g hg).1
    have mem : (N'.val.map g.op m : N'.val.obj (op Y)) ∈ Submodule.span (A.obj.obj (op Y))
        (Set.range e) := by rw [gen]; trivial
    change (N'.val.map (a ≫ g).op m : N'.val.obj (op V)) ∈
      Submodule.span (A.obj.obj (op V)) (Set.range e')
    rw [show (N'.val.map (a ≫ g).op m : N'.val.obj (op V)) = N'.val.map a.op
      (N'.val.map g.op m) from ConcreteCategory.congr_hom (N'.val.presheaf.map_comp g.op a.op) m]
    generalize (N'.val.map g.op m : N'.val.obj (op Y)) = z0 at mem ⊢
    induction mem using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact Submodule.subset_span ⟨i, ConcreteCategory.congr_hom (N'.val.presheaf.map_comp g.op a.op) (x i)⟩
    | zero =>
      rw [show (N'.val.map a.op 0 : N'.val.obj (op V)) = 0 from map_zero (N'.val.map a.op).hom]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [show (N'.val.map a.op (x + y) : N'.val.obj (op V)) =
        N'.val.map a.op x + N'.val.map a.op y from map_add (N'.val.map a.op).hom x y]
      exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      rw [N'.val.map_smul]
      exact Submodule.smul_mem _ _ hx
  · intro V k c hc
    refine ⟨_, cover V, ?_⟩
    rintro B h ⟨Y, a, g, hg, rfl⟩
    obtain ⟨l, hl⟩ := (loc Y (g ≫ k) hg).2
    let u (i : I) : N'.val.obj (op V) := N'.val.map k.op (x i)
    let z (i : I) : P.val.obj (op B) := P.val.map ((a ≫ g) ≫ k).op (y i)
    have eq (i : I) : z i = P.val.map a.op (l (N'.val.map g.op (u i))) := by
      have e : (N'.val.map g.op (u i) : N'.val.obj (op Y)) = N'.val.map (g ≫ k).op (x i) :=
        (ConcreteCategory.congr_hom (N'.val.presheaf.map_comp k.op g.op) (x i)).symm
      rw [e, show l (N'.val.map (g ≫ k).op (x i)) = P.val.map (g ≫ k).op (y i) from hl i]
      unfold z
      rw [Category.assoc]
      exact ConcreteCategory.congr_hom (P.val.presheaf.map_comp (g ≫ k).op a.op) (y i)
    have az : (P.val.map a.op (l (N'.val.map g.op 0)) : P.val.obj (op B)) = 0 := by
      rw [show (N'.val.map g.op 0 : N'.val.obj (op Y)) = 0 from map_zero (N'.val.map g.op).hom,
        map_zero]
      exact map_zero (P.val.map a.op).hom
    have aa (x y : N'.val.obj (op V)) :
        (P.val.map a.op (l (N'.val.map g.op (x + y))) : P.val.obj (op B)) =
          P.val.map a.op (l (N'.val.map g.op x)) + P.val.map a.op (l (N'.val.map g.op y)) := by
      rw [show (N'.val.map g.op (x + y) : N'.val.obj (op Y)) =
        N'.val.map g.op x + N'.val.map g.op y from map_add (N'.val.map g.op).hom x y, map_add]
      exact map_add (P.val.map a.op).hom _ _
    have aux (d : I →₀ A.obj.obj (op V)) :
        Finsupp.linearCombination (A.obj.obj (op B)) z
          (Finsupp.mapRange (A.obj.map (a ≫ g).op).hom (map_zero _) d) =
          (P.val.map a.op (l (N'.val.map g.op
            (Finsupp.linearCombination (A.obj.obj (op V)) u d))) : P.val.obj (op B)) := by
      induction d using Finsupp.induction_linear with
      | zero => rw [Finsupp.mapRange_zero, map_zero, map_zero, az]
      | add r s hr hs => rw [Finsupp.mapRange_add (map_add _), map_add, hr, hs, map_add, aa]
      | single i r =>
        rw [Finsupp.mapRange_single, Finsupp.linearCombination_single,
          Finsupp.linearCombination_single, N'.val.map_smul, map_smul, P.val.map_smul, eq]
        exact congrArg (fun c : A.obj.obj (op B) => c • P.val.map a.op (l (N'.val.map g.op (u i))))
          (ConcreteCategory.congr_hom (A.obj.map_comp g.op a.op) r)
    change Finsupp.linearCombination (A.obj.obj (op V)) u c = 0 at hc
    exact (aux c).trans (by rw [hc, az])

end HodgeAtoms.Stack
