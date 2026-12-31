module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.pair_product
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.pair_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_presentation

public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory
open HodgeAtoms.Stack
namespace HodgeAtoms
universe u w

/-- A rigid universal first frame, followed by the relative scheme of second frames, presents the stack as a quotient by the product group. Its torsors read both frames on all tests, compatibly with both actions and with arrows in each fibre. -/
theorem framePairPresentation {S0 : Scheme.{u}} {P U G H : Over S0} [GrpObj G] [GrpObj H]
    [Smooth (G ⊗ H).hom] (F : LocallyDiscrete (Over S0)ᵒᵖ ⥤ᵖ Cat.{u, u+1})
    (hG : ∀ T : (Over S0)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    [F.IsStack (Scheme.fppfTopology.over S0)]
    (A B : FrameTransportSystem.{u,w} F) (X : FrameBasisAction A G) (Y : FrameBasisAction B H)
    (b : U ⟶ P) (x : F.obj ⟨op P⟩) (φ : A.Fr P x)
    (ψ : B.Fr U ((F.map b.op.toLoc).toFunctor.obj x))
    (first : ∀ T Y (α : A.Fr T Y), ∃! p : T ⟶ P,
      ∃ f : (F.map p.op.toLoc).toFunctor.obj x ⟶ Y, A.push f (A.pull p φ) = α)
    (rigid : ∀ T Y (p : T ⟶ P) (f g : (F.map p.op.toLoc).toFunctor.obj x ⟶ Y),
      A.push f (A.pull p φ) = A.push g (A.pull p φ) → f = g)
    (second : ∀ T (p : T ⟶ P) (β : B.Fr T ((F.map p.op.toLoc).toFunctor.obj x)),
      ∃! l : T ⟶ U, ∃ h : l ≫ b = p,
        B.push ((F.mapComp' b.op.toLoc l.op.toLoc p.op.toLoc (by subst h; rfl)).inv.toNatTrans.app x)
          (B.pull l ψ) = β)
    (ha : ∀ (T : Over S0) (ξ : F.obj ⟨op T⟩) (t : T.left), ∃ V : T.left.Opens, t ∈ V ∧
      Nonempty (A.Fr (Over.mk (V.ι ≫ T.hom))
        ((F.map (Over.homMk V.ι : Over.mk (V.ι ≫ T.hom) ⟶ T).op.toLoc).toFunctor.obj ξ)))
    (hb : ∀ (T : Over S0) (ξ : F.obj ⟨op T⟩) (t : T.left), ∃ V : T.left.Opens, t ∈ V ∧
      Nonempty (B.Fr (Over.mk (V.ι ≫ T.hom))
        ((F.map (Over.homMk V.ι : Over.mk (V.ι ≫ T.hom) ⟶ T).op.toLoc).toFunctor.obj ξ))) :
    let u := (F.map b.op.toLoc).toFunctor.obj x
    let Fr := fun T ξ => A.Fr T ξ × B.Fr T ξ
    let push := fun T ξ ζ (f : ξ ⟶ ζ) (v : Fr T ξ) => (A.push f v.1, B.push f v.2)
    let pull := fun (T' T : Over S0) (a : T' ⟶ T) ξ (v : Fr T ξ) => (A.pull a v.1, B.pull a v.2)
    let act := fun (T : Over S0) ξ (g : T ⟶ G ⊗ H) (v : Fr T ξ) =>
      (X.act (g ≫ fst G H) v.1, Y.act (g ≫ snd G H) v.2)
    let φu : Fr U u := (A.pull b φ, ψ)
    ∃ action : ModObj (G ⊗ H) U, letI := action
    ∃ Θ : F.StrongTrans (quotientSlice (G ⊗ H) U),
      (∀ T : Over S0, (Θ.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
      ∀ S : Over S0,
        let Q : F.obj ⟨op S⟩ → QuotientStackObj (G ⊗ H) U S := fun ξ => (Θ.app ⟨op S⟩).toFunctor.obj ξ
        ∃ τ : ∀ ξ : F.obj ⟨op S⟩, Fr (Q ξ).E ((F.map (Q ξ).π.op.toLoc).toFunctor.obj ξ),
          let tr : ∀ (ξ : F.obj ⟨op S⟩) (T : Over S0) (t : T ⟶ S) (l : T ⟶ (Q ξ).E),
              l ≫ (Q ξ).π = t → Fr T ((F.map t.op.toLoc).toFunctor.obj ξ) := fun ξ T t l h =>
            push T _ _ ((F.mapComp' (Q ξ).π.op.toLoc l.op.toLoc t.op.toLoc
              (by subst h; rfl)).inv.toNatTrans.app ξ) (pull T _ l _ (τ ξ))
          (∀ ξ (T : Over S0) (t : T ⟶ S) (φ : Fr T ((F.map t.op.toLoc).toFunctor.obj ξ)),
              ∃! l : T ⟶ (Q ξ).E, ∃ h : l ≫ (Q ξ).π = t, tr ξ T t l h = φ) ∧
          (∀ ξ (T : Over S0) (g : T ⟶ (G ⊗ H)) (l : T ⟶ (Q ξ).E),
              ∃ h : (g • l) ≫ (Q ξ).π = l ≫ (Q ξ).π,
                tr ξ T _ (g • l) h = act T _ g (tr ξ T _ l rfl)) ∧
          (∀ ξ, ∃ α : (F.map (Q ξ).eps.op.toLoc).toFunctor.obj u ⟶
              (F.map (Q ξ).π.op.toLoc).toFunctor.obj ξ,
              push (Q ξ).E _ _ α (pull (Q ξ).E U (Q ξ).eps u φu) = τ ξ) ∧
          ∀ (ξ ζ : F.obj ⟨op S⟩) (a : ξ ⟶ ζ),
            let v : Q ξ ⟶ Q ζ := (Θ.app ⟨op S⟩).toFunctor.map a
            ∃ h : v.u ≫ (Q ζ).π = (Q ξ).π,
              tr ζ (Q ξ).E (Q ξ).π v.u h =
                push (Q ξ).E _ _ ((F.map (Q ξ).π.op.toLoc).toFunctor.map a) (τ ξ) := by
  intro u Fr push pull act φu
  let C := A.pair B
  let D := FrameBasisAction.pair A B X Y
  have huniv := framePairUniversal A B b φ ψ (fun T => hG (op T)) first rigid second
  obtain ⟨action, hact⟩ := frameModObjOfUniversal C (x := u) φu D huniv
  letI := action
  refine ⟨action, ?_⟩
  exact framePresentation_exists (G := G ⊗ H) (P := U) F hG Fr push pull
    (fun _ _ v => C.push_id v) (fun _ _ _ _ f g v => C.push_comp f g v)
    (fun _ _ a _ _ f v => C.pull_push a f v)
    (fun _ _ _ a c _ v => C.pull_comp a c v) act
    (fun _ _ g h v => D.mul g h v) (fun _ _ _ f g v => D.push f g v)
    (fun _ _ a _ g v => D.pull a g v) (fun _ _ v w => D.torsor v w)
    u φu huniv (framePairRigid A B b φ ψ rigid) hact
    (fun T ξ t => framePairLocal A B T ξ t (ha T ξ t) (hb T ξ t))

end HodgeAtoms
