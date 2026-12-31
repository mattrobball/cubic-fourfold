module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graft_marks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_graft
public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
/-- Reassemble a star after an output-oriented cut. A selected set of
original labels stays free if its lifts and the new node are free. -/
theorem bigJFixed_graft_family {S : Scheme.{0}} {Y F : Over S} (i : F ⟶ Y)
    {V : Over S} [Nonempty V.left]
    {m l k : ℕ} (G : MarkedMapObject Y.hom V.hom (m+1))
    (P : MarkedMapObject Y.hom V.hom (l+1+1)) (Q : MarkedMapObject Y.hom V.hom (k+1))
    {e : OneNodeMarks (Fin.last (l+1)) (Fin.last k) ≃ Fin (m+1)}
    (out : e (.inl (finSuccAboveEquiv (Fin.last _) (Fin.last l))) = Fin.last m) :
    let fam := fun {j} (M : MarkedMapObject Y.hom V.hom j) =>
      (⟨V,M⟩ : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor Y.hom j))
    ∀ c : OneNodeGlued (Fin.last _) (Fin.last _) e (fam P) (fam Q) (fam G),
      c.baseLeft = Iso.refl V → c.baseRight = Iso.refl V →
    let τ := Equiv.swap (Fin.last l).castSucc (Fin.last (l+1))
    let M : MarkedMapObject Y.hom V.hom (l+1+1) :=
      ⟨⟨P.of.obj.reindex τ.toEmbedding,P.of.property⟩⟩
    let L := fun a => e (.inl (finSuccAboveEquiv (Fin.last _) a))
    ∀ H : ∀ {n : ℕ}, MarkedMapObject Y.hom V.hom (n+1) → Prop,
    let star := fun {n} (X : MarkedMapObject Y.hom V.hom (n+1)) (U : Fin n → Prop) =>
      ∃ d : BigJFixedStarFamily i (B := V) X,
        (∀ j (b : Fin (d.count j)) (x : V.left),
          d.right j ((d.arm j).of.obj.curve.marking b.castSucc x) ∉ Set.range d.left) ∧
        (∀ j, H (d.arm j)) ∧ ∀ a, U a → ∃ w : Fin d.slots, w ∉ Set.range d.slot ∧
          d.centre.of.obj.curve.marking w.castSucc ≫ d.left = X.of.obj.curve.marking a.castSucc
    ∀ (A : Fin (l+1) → Prop) (B : Fin m → Prop),
      A (Fin.last l) →
      (∀ b, B b → ∃ a, a ≠ Fin.last l ∧ L a = b.castSucc ∧ A a) →
      Q.of.obj.IsStableMap → H Q → star M A → star G B := by
  intro fam c cl cr τ M L H star A B hn lift stable hQ ih
  obtain ⟨d,avoid,old,free⟩ := ih
  obtain ⟨w,hw,node⟩ := free _ hn
  obtain ⟨output,keep,_,_,marks⟩ := bigJFixed_graft_marks G P Q out c cl cr
  have po : IsPushout (M.of.obj.curve.marking (Fin.last l).castSucc)
      (Q.of.obj.curve.marking (Fin.last _)) c.left c.right := by
    have h := c.isPushout
    rw [cl,cr] at h
    change IsPushout (𝟙 _ ≫ P.of.obj.curve.marking (Fin.last _))
      (𝟙 _ ≫ Q.of.obj.curve.marking (Fin.last _)) _ _ at h
    change IsPushout (P.of.obj.curve.marking (τ (Fin.last l).castSucc)) _ _ _
    rw [Equiv.swap_apply_left]
    rwa [Category.id_comp,Category.id_comp] at h
  have pb : c.left ≫ G.of.obj.curve.toBase = M.of.obj.curve.toBase := by
    have h := c.left_base
    rw [cl] at h
    exact h.trans (Category.comp_id _)
  have qb : c.right ≫ G.of.obj.curve.toBase = Q.of.obj.curve.toBase := by
    have h := c.right_base
    rw [cr] at h
    exact h.trans (Category.comp_id _)
  obtain ⟨D,hD,arms,hkeep⟩ := bigJFixed_star_graft G M Q d avoid w hw (Fin.last l)
    node stable c.left c.right po pb qb c.left_map c.right_map output marks
  refine ⟨D,hD,arms H hQ old,?_⟩
  intro b hb
  obtain ⟨a,ne,ha,h⟩ := lift b hb
  obtain ⟨v,hv,eq⟩ := hkeep a ne (free a h)
  exact ⟨v,hv,eq.trans ((keep a ne).trans (congrArg _ ha))⟩
end HodgeAtoms
